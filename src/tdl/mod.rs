mod print;
mod rewrite;

use std::{
    collections::{HashMap, HashSet},
    fmt::{self, Display},
};

use thiserror::Error;

use crate::{
    name::{MAX_QUOTE_BYTES, NameError, NamespaceName, RelationName, quote},
    namespace::{Constraint, IDENTITY, Namespace, Problem, RewriteDepth},
    problems::Problems,
    rewrite::Rewrite,
};
pub use print::print;
pub use rewrite::{ErrorKind, Place};

use rewrite::{Cursor, Failure, Lexeme, Parser, Token, lex, syntax};

pub const DEFAULT_MAX_ERRORS: usize = 50;

pub const OUTSIDE: &str = "..";

pub type Named = Namespace<RelationName, NamespaceName>;

pub type NamedConstraint = Constraint<NamespaceName, RelationName>;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Settings {
    pub depth: RewriteDepth,
    pub errors: usize,
}

impl Default for Settings {
    fn default() -> Self {
        Self {
            depth: RewriteDepth::default(),
            errors: DEFAULT_MAX_ERRORS,
        }
    }
}

#[derive(Debug)]
pub struct NamespaceDocument {
    pub namespace: NamespaceName,
    pub relations: Named,
}

impl NamespaceDocument {
    pub fn references(&self) -> impl Iterator<Item = Reference> {
        references(&self.namespace, &self.relations)
    }

    pub fn into_parts(self) -> (NamespaceName, Named) {
        (self.namespace, self.relations)
    }
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Reference {
    pub namespace: NamespaceName,
    pub relation: Option<RelationName>,
}

impl Display for Reference {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.relation {
            None => self.namespace.fmt(f),
            Some(relation) => write!(f, "{}#{relation}", self.namespace),
        }
    }
}

pub fn references(own: &NamespaceName, relations: &Named) -> impl Iterator<Item = Reference> {
    let outside =
        move |constraint| Constraint::namespace(constraint).filter(|&namespace| namespace != own);
    let factset_namespaces: HashMap<_, Vec<_>> = relations
        .relations()
        .map(|(factset, _)| {
            let mut seen = HashSet::new();
            let namespaces = relations
                .constraints(factset)
                .iter()
                .filter_map(outside)
                .filter(|&namespace| seen.insert(namespace))
                .collect();
            (factset, namespaces)
        })
        .collect();
    let mut referred = Vec::new();
    let mut groups: HashMap<_, Group> = HashMap::new();
    let mut walked = HashSet::new();
    for (relation, rewrite) in relations.relations() {
        for constraint in relations.constraints(relation) {
            let Some(namespace) = outside(constraint) else {
                continue;
            };
            let set = match constraint {
                Constraint::Identity | Constraint::Resource(_) => None,
                Constraint::Subjectset(_, set) => Some(set),
            };
            group(&mut groups, &mut referred, set)
                .constrained
                .push(namespace);
        }
        for (factset, computed) in rewrite.fact_tos() {
            if walked.insert((factset, computed)) {
                group(&mut groups, &mut referred, Some(computed))
                    .factsets
                    .push(factset);
            }
        }
    }
    referred.into_iter().flat_map(move |relation| {
        let Group {
            constrained,
            factsets,
        } = groups.remove(&relation).unwrap_or_default();
        let followed_into = factsets
            .into_iter()
            .filter_map(|factset| factset_namespaces.get(factset))
            .flatten()
            .copied();
        let mut seen = HashSet::new();
        let namespaces: Vec<_> = constrained
            .into_iter()
            .chain(followed_into)
            .filter(|&namespace| seen.insert(namespace))
            .collect();
        namespaces.into_iter().map(move |namespace| Reference {
            namespace: namespace.clone(),
            relation: relation.cloned(),
        })
    })
}

#[derive(Default)]
struct Group<'n> {
    constrained: Vec<&'n NamespaceName>,
    factsets: Vec<&'n RelationName>,
}

fn group<'g, 'n>(
    groups: &'g mut HashMap<Option<&'n RelationName>, Group<'n>>,
    referred: &mut Vec<Option<&'n RelationName>>,
    relation: Option<&'n RelationName>,
) -> &'g mut Group<'n> {
    groups.entry(relation).or_insert_with(|| {
        referred.push(relation);
        Group::default()
    })
}

#[derive(Debug, Error)]
#[error(
    "{}{}{kind}",
    Self::at(*.place),
    Self::within(
        .namespace.as_ref().filter(|namespace| !.kind.names_namespace(namespace)),
        .relation.as_ref().filter(|relation| !.kind.names_relation(relation))
    )
)]
pub struct TdlError {
    pub namespace: Option<String>,
    pub relation: Option<String>,
    pub place: Option<Place>,
    pub kind: ErrorKind,
}

impl TdlError {
    fn at(place: Option<Place>) -> String {
        place.map_or_else(String::new, |Place { line, column }| {
            format!("line {line}, column {column}: ")
        })
    }

    fn within(namespace: Option<&String>, relation: Option<&String>) -> String {
        match (namespace, relation) {
            (Some(namespace), Some(relation)) => {
                format!("namespace '{namespace}', relation '{relation}': ")
            }
            (Some(namespace), None) => format!("namespace '{namespace}': "),
            (None, Some(relation)) => format!("relation '{relation}': "),
            (None, None) => String::new(),
        }
    }
}

#[derive(Debug, Error, PartialEq, Eq)]
#[error(
    "{}{}{kind}",
    TdlError::at(Some(*.place)),
    TdlError::within(.namespace.as_ref().filter(|_| !.kind.names_its_namespace()), None)
)]
pub struct Warning {
    pub namespace: Option<String>,
    pub place: Place,
    pub kind: WarningKind,
}

#[derive(Debug, Error, PartialEq, Eq)]
pub enum WarningKind {
    #[error(
        "a constraint names namespace '{0}', which isn't in the document; '..' before it marks a namespace outside"
    )]
    NotInDocument(String),
    #[error("'..' outside any theory changes nothing")]
    DotsOutsideTheory,
    #[error("theory '{0}' opens more than one section")]
    TheoryReopened(String),
    #[error("namespace '{0}' declares no relations")]
    NoRelations(String),
}

impl WarningKind {
    fn names_its_namespace(&self) -> bool {
        matches!(self, WarningKind::NoRelations(_))
    }
}

#[derive(Debug)]
pub struct Parsed {
    pub namespaces: Vec<NamespaceDocument>,
    pub warnings: Vec<Warning>,
}

pub type Refusal = Problems<TdlError>;

const HEADER_OR_END: &str = "'namespace:', 'theory:' or the end";
const RELATION: &str = "a relation, 'namespace:', 'theory:' or the end";
const CONSTRAINT: &str = "a constraint";
const AFTER_CONSTRAINT: &str = "',' or '>'";
const AFTER_CONSTRAINTS: &str = "':', a relation, 'namespace:', 'theory:' or the end";

pub fn parse(text: &str) -> Result<Parsed, Refusal> {
    parse_with(text, Settings::default())
}

pub fn parse_with(text: &str, settings: Settings) -> Result<Parsed, Refusal> {
    if text.starts_with('\u{feff}') {
        return Err(Problems(vec![unplaced(ErrorKind::ByteOrderMark)]));
    }
    let lexemes = lex(text);
    let mut reader = Reader {
        text,
        cursor: Cursor::new(&lexemes, 0, lexemes.len()),
        depth: settings.depth,
        cap: settings.errors,
        errors: Vec::new(),
        warnings: Vec::new(),
        opened_theories: HashSet::new(),
        nameless: false,
        unmarked_namespaces: Vec::new(),
    };
    let namespaces = reader.document();
    match reader.finish() {
        None => Ok(Parsed {
            warnings: reader.warnings(&namespaces),
            namespaces,
        }),
        Some(errors) => Err(Problems(errors)),
    }
}

pub fn parse_one(text: &str) -> Result<NamespaceDocument, Refusal> {
    let mut namespaces = parse(text)?.namespaces;
    match namespaces.len() {
        1 => Ok(namespaces.remove(0)),
        count => Err(Problems(vec![unplaced(ErrorKind::ManyNamespaces(count))])),
    }
}

fn joins_into_name(token: Token) -> bool {
    matches!(token, Token::Name | Token::This | Token::Unknown)
}

fn unplaced(kind: ErrorKind) -> TdlError {
    TdlError {
        namespace: None,
        relation: None,
        place: None,
        kind,
    }
}

pub fn constraint(text: &str) -> Result<NamedConstraint, NameError> {
    Theory::None.constraint(text)
}

enum Theory {
    None,
    Named(NamespaceName),
    Missing,
    Failed(String),
}

impl Theory {
    fn failed(name: &str) -> Self {
        Theory::Failed(name.chars().take(MAX_QUOTE_BYTES).collect())
    }

    fn qualify(&self, written: &str) -> Result<NamespaceName, (NameError, NamespaceName)> {
        let unchecked = |name: String| NamespaceName::new_unchecked(name);
        match self {
            Theory::None | Theory::Missing => written
                .parse()
                .map_err(|error| (error, unchecked(written.to_owned()))),
            Theory::Named(theory) => {
                let full = format!("{theory}.{written}");
                full.parse().map_err(|error| (error, unchecked(full)))
            }
            Theory::Failed(theory) => {
                let full = unchecked(format!("{theory}.{written}"));
                match written.parse::<NamespaceName>() {
                    Ok(_) => Ok(full),
                    Err(error) => Err((error, full)),
                }
            }
        }
    }

    fn constraint(&self, text: &str) -> Result<NamedConstraint, NameError> {
        if text == IDENTITY {
            return Ok(Constraint::Identity);
        }
        let whole = |error| match error {
            NameError::Invalid(_) => NameError::Invalid(quote(text)),
            other => other,
        };
        let namespace = |written: &str| {
            match written.strip_prefix(OUTSIDE) {
                Some(full) => full.parse().map(|name| match self {
                    Theory::Missing => NamespaceName::new_unchecked(written),
                    _ => name,
                }),
                None => self.qualify(written).map_err(|(error, _)| error),
            }
            .map_err(whole)
        };
        Ok(match text.split_once('#') {
            None => Constraint::Resource(namespace(text)?),
            Some((written, relation)) => {
                Constraint::Subjectset(namespace(written)?, relation.parse().map_err(whole)?)
            }
        })
    }
}

struct Reader<'l, 'a> {
    text: &'a str,
    cursor: Cursor<'l, 'a>,
    depth: RewriteDepth,
    cap: usize,
    errors: Vec<TdlError>,
    warnings: Vec<Warning>,
    opened_theories: HashSet<NamespaceName>,
    nameless: bool,
    unmarked_namespaces: Vec<(NamespaceName, Place, NamespaceName)>,
}

impl<'a> Reader<'_, 'a> {
    fn token(&self, at: usize) -> Token {
        self.cursor
            .lexemes
            .get(at)
            .map_or(Token::End, |lexeme| lexeme.token)
    }

    fn inside_name(&self) -> bool {
        let start = self.cursor.peek().start;
        self.cursor
            .at
            .checked_sub(1)
            .and_then(|at| self.cursor.lexemes.get(at))
            .is_some_and(|before| joins_into_name(before.token) && before.end == start)
    }

    fn at_keyword(&self, keyword: &str) -> bool {
        let lexeme = self.cursor.peek();
        lexeme.token == Token::Name
            && lexeme.text == keyword
            && !self.inside_name()
            && self.token(self.cursor.at + 1) == Token::Colon
    }

    fn at_header(&self) -> bool {
        self.at_keyword("namespace") || self.at_keyword("theory")
    }

    fn at_relation(&self) -> bool {
        matches!(self.cursor.peek().token, Token::Name | Token::This)
            && !self.inside_name()
            && matches!(
                self.token(self.written_name_end()),
                Token::Less | Token::Colon
            )
    }

    fn at_boundary(&self) -> bool {
        self.cursor.peek().token == Token::End || self.at_relation()
    }

    fn push(
        &mut self,
        namespace: Option<&NamespaceName>,
        relation: Option<&str>,
        (place, kind): Failure,
    ) {
        let error = TdlError {
            namespace: namespace
                .filter(|_| !self.nameless)
                .map(|name| quote(name.as_str())),
            relation: relation.map(quote),
            place,
            kind,
        };
        let at = self.errors.partition_point(|held| held.place <= place);
        self.errors.insert(at, error);
        self.errors.truncate(self.cap.saturating_add(1));
    }

    fn at_greater(&self) -> bool {
        self.cursor.peek().token == Token::Greater
    }

    fn at_list_end(&self) -> bool {
        matches!(self.cursor.peek().token, Token::Greater | Token::Less) || self.at_header()
    }

    fn list_closes(&mut self) -> bool {
        let start = self.cursor.at;
        self.skip_until(Self::at_list_end);
        let closes = self.at_greater();
        self.cursor.at = start;
        closes
    }

    fn recover(&mut self) {
        self.skip_until(Self::at_boundary);
    }

    fn skip_until(&mut self, stop: fn(&Self) -> bool) {
        let end = self.cursor.lexemes.len() - 1;
        for at in self.cursor.at..end {
            self.cursor.at = at;
            if stop(self) {
                return;
            }
        }
        self.cursor.at = end;
    }

    fn written_name_unless_relation(&mut self) -> Option<(Lexeme<'a>, &'a str)> {
        if !joins_into_name(self.cursor.peek().token) || self.at_relation() {
            return None;
        }
        Some(self.written_name())
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "a written name starts with a lexeme that joins, so end is past at"
    )]
    fn written_name(&mut self) -> (Lexeme<'a>, &'a str) {
        let first = self.cursor.peek();
        let end = self.written_name_end();
        self.cursor.at = end;
        (
            first,
            &self.text[first.start..self.cursor.lexemes[end - 1].end],
        )
    }

    fn written_name_end(&self) -> usize {
        let mut end = self.cursor.peek().start;
        let mut next = self.cursor.at;
        for lexeme in self.cursor.lexemes.iter().skip(self.cursor.at) {
            if !joins_into_name(lexeme.token) || lexeme.start != end {
                break;
            }
            end = lexeme.end;
            next += 1;
        }
        next
    }

    fn document(&mut self) -> Vec<NamespaceDocument> {
        let mut theory = Theory::None;
        let mut namespaces = Vec::new();
        let mut seen = HashSet::new();
        let mut seen_in_section = HashSet::new();
        for _ in 0..self.cursor.lexemes.len() {
            if self.errors.len() > self.cap {
                break;
            }
            if self.at_keyword("theory") {
                theory = self.theory();
                seen_in_section.clear();
            } else if self.at_keyword("namespace") {
                let place = self.cursor.next().place;
                self.cursor.next();
                let name = match self.namespace_name(&theory) {
                    Ok(name) => {
                        let declared = match theory {
                            Theory::Missing | Theory::Failed(_) => &mut seen_in_section,
                            Theory::None | Theory::Named(_) => &mut seen,
                        };
                        if !declared.insert(name.clone()) {
                            let kind = ErrorKind::DuplicateNamespace(quote(name.as_str()));
                            self.push(Some(&name), None, (Some(place), kind));
                        }
                        name
                    }
                    Err(name) => name,
                };
                if let Some(relations) = self.relations(&name, &theory) {
                    if relations.relations().next().is_none() {
                        let kind = WarningKind::NoRelations(quote(name.as_str()));
                        self.warn(Some(&name), place, kind);
                    }
                    namespaces.push(NamespaceDocument {
                        namespace: name,
                        relations,
                    });
                }
            } else if self.cursor.peek().token == Token::End {
                break;
            } else {
                let failure = syntax(self.cursor.next(), HEADER_OR_END);
                self.push(None, None, failure);
                self.skip_until(Self::at_header);
            }
        }
        if namespaces.is_empty() && self.errors.is_empty() {
            let place = Some(self.cursor.peek().place);
            self.push(None, None, (place, ErrorKind::NoNamespace));
        }
        namespaces
    }

    fn theory(&mut self) -> Theory {
        let header = self.cursor.next().place;
        self.cursor.next();
        let Some((first, written)) = self.written_name_unless_relation() else {
            let failure = syntax(self.cursor.peek(), "a theory name");
            self.push(None, None, failure);
            return Theory::Missing;
        };
        let place = Some(first.place);
        if written.contains('.') {
            let kind = ErrorKind::DottedTheory(quote(written));
            self.push(None, None, (place, kind));
            return Theory::failed(written);
        }
        let name = match written.parse::<NamespaceName>() {
            Ok(name) => name,
            Err(error) => {
                self.push(None, None, (place, ErrorKind::Name(error)));
                return Theory::failed(written);
            }
        };
        if self.cursor.peek().token == Token::End || self.at_keyword("theory") {
            let kind = ErrorKind::EmptyTheory(quote(name.as_str()));
            self.push(None, None, (Some(header), kind));
        }
        if !self.opened_theories.insert(name.clone()) {
            self.warn(
                None,
                header,
                WarningKind::TheoryReopened(quote(name.as_str())),
            );
        }
        Theory::Named(name)
    }

    fn namespace_name(&mut self, theory: &Theory) -> Result<NamespaceName, NamespaceName> {
        let written = self.written_name_unless_relation();
        self.nameless = written.is_none() || matches!(theory, Theory::Missing);
        let Some((first, written)) = written else {
            let failure = syntax(self.cursor.peek(), "a namespace name");
            self.push(None, None, failure);
            return Err(NamespaceName::new_unchecked(""));
        };
        theory.qualify(written).map_err(|(error, name)| {
            let failure = (Some(first.place), ErrorKind::Name(error));
            self.push(Some(&name), None, failure);
            name
        })
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "a problem's at is the position of one of the relations"
    )]
    fn relations(&mut self, namespace: &NamespaceName, theory: &Theory) -> Option<Named> {
        let mut relations = Vec::new();
        let mut written_at = Vec::new();
        for _ in 0..self.cursor.lexemes.len() {
            if self.cursor.peek().token == Token::End || self.at_header() {
                break;
            }
            if !self.at_relation() {
                let failure = syntax(self.cursor.next(), RELATION);
                self.push(Some(namespace), None, failure);
                self.recover();
                continue;
            }
            let (lexeme, written) = self.written_name();
            let name = written.parse().unwrap_or_else(|error| {
                let failure = (Some(lexeme.place), ErrorKind::Name(error));
                self.push(Some(namespace), Some(written), failure);
                RelationName::new_unchecked(written)
            });
            let (mut constraints, mut failed) = if self.cursor.peek().token == Token::Less {
                self.cursor.next();
                self.constraints(namespace, &name, theory)
            } else {
                (Vec::new(), false)
            };
            let rewrite = if self.cursor.peek().token == Token::Colon {
                self.cursor.next();
                self.rewrite(namespace, &name)
            } else if self.at_boundary() {
                Some(Rewrite::This)
            } else {
                let failure = syntax(self.cursor.next(), AFTER_CONSTRAINTS);
                self.push(Some(namespace), Some(name.as_str()), failure);
                self.recover();
                None
            };
            failed |= rewrite.is_none();
            let rewrite = rewrite.unwrap_or(Rewrite::This);
            if failed {
                if !rewrite.reads_this() {
                    constraints.clear();
                } else if constraints.is_empty() {
                    constraints.push(Constraint::Identity);
                }
            }
            written_at.push((written, lexeme.place));
            relations.push((name, rewrite, constraints));
        }
        match Namespace::with_own_references(relations, self.depth, namespace) {
            Ok(relations) => Some(relations),
            Err(problems) => {
                for Problem { at, error } in problems {
                    let (written, place) = written_at[at];
                    let failure = (Some(place), ErrorKind::Namespace(error));
                    self.push(Some(namespace), Some(written), failure);
                }
                None
            }
        }
    }

    fn constraints(
        &mut self,
        namespace: &NamespaceName,
        name: &RelationName,
        theory: &Theory,
    ) -> (Vec<NamedConstraint>, bool) {
        let mut constraints = Vec::new();
        let closed = self.list_closes();
        for _ in 0..self.cursor.lexemes.len() {
            let failure = match self.constraint(namespace, theory, closed) {
                Ok(constraint) => {
                    constraints.push(constraint);
                    match self.cursor.peek().token {
                        Token::Comma => {
                            self.cursor.next();
                            continue;
                        }
                        Token::Greater => {
                            self.cursor.next();
                            return (constraints, false);
                        }
                        _ => syntax(self.cursor.peek(), AFTER_CONSTRAINT),
                    }
                }
                Err(failure) => failure,
            };
            self.push(Some(namespace), Some(name.as_str()), failure);
            break;
        }
        if closed {
            self.skip_until(Self::at_greater);
            self.cursor.next();
        } else {
            self.recover();
        }
        (constraints, true)
    }

    fn constraint(
        &mut self,
        namespace: &NamespaceName,
        theory: &Theory,
        closed: bool,
    ) -> Result<NamedConstraint, Failure> {
        if !joins_into_name(self.cursor.peek().token) || (!closed && self.at_relation()) {
            return Err(syntax(self.cursor.peek(), CONSTRAINT));
        }
        let (first, written) = self.written_name();
        let constraint = theory
            .constraint(written)
            .map_err(|error| (Some(first.place), ErrorKind::Name(error)))?;
        if !written.starts_with(OUTSIDE) {
            if let Some(named) = constraint.namespace() {
                self.unmarked_namespaces
                    .push((namespace.clone(), first.place, named.clone()));
            }
        } else if matches!(theory, Theory::None) {
            self.warn(Some(namespace), first.place, WarningKind::DotsOutsideTheory);
        }
        Ok(constraint)
    }

    fn rewrite(
        &mut self,
        namespace: &NamespaceName,
        name: &RelationName,
    ) -> Option<Rewrite<RelationName>> {
        let start = self.cursor.at;
        self.recover();
        Parser::within(
            self.cursor.lexemes,
            start,
            self.cursor.at,
            self.depth.levels(),
        )
        .parse()
        .map_err(|failure| self.push(Some(namespace), Some(name.as_str()), failure))
        .ok()
    }

    fn warn(&mut self, namespace: Option<&NamespaceName>, place: Place, kind: WarningKind) {
        self.warnings.push(Warning {
            namespace: namespace.map(|name| quote(name.as_str())),
            place,
            kind,
        });
    }

    fn warnings(&mut self, namespaces: &[NamespaceDocument]) -> Vec<Warning> {
        let declared: HashSet<_> = namespaces
            .iter()
            .map(|document| &document.namespace)
            .collect();
        for (namespace, place, named) in std::mem::take(&mut self.unmarked_namespaces) {
            if !declared.contains(&named) {
                let kind = WarningKind::NotInDocument(quote(named.as_str()));
                self.warn(Some(&namespace), place, kind);
            }
        }
        let mut warnings = std::mem::take(&mut self.warnings);
        warnings.sort_by_key(|warning| warning.place);
        warnings
    }

    fn finish(&mut self) -> Option<Vec<TdlError>> {
        if self.errors.is_empty() {
            return None;
        }
        let mut errors = std::mem::take(&mut self.errors);
        if errors.len() > self.cap {
            errors.truncate(self.cap);
            errors.push(unplaced(ErrorKind::TooManyErrors(self.cap)));
        }
        Some(errors)
    }
}
