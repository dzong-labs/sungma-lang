use thiserror::Error;

use crate::{
    name::{NameError, RelationName, quote},
    namespace::NamespaceError,
    non_empty::NonEmpty,
    rewrite::Rewrite,
};

#[derive(Debug, Error)]
pub enum ErrorKind {
    #[error("a document doesn't start with a byte-order mark")]
    ByteOrderMark,
    #[error("a comment doesn't hold '{0}'")]
    CommentCharacter(String),
    #[error("a document declares no namespace")]
    NoNamespace,
    #[error("a document here declares one namespace, not {0}")]
    ManyNamespaces(usize),
    #[error("theory '{0}' declares no namespace")]
    EmptyTheory(String),
    #[error("theory '{0}' isn't one name: a theory name has no dot")]
    DottedTheory(String),
    #[error(transparent)]
    Name(NameError),
    #[error("expected {expected}, found {found}")]
    Syntax {
        found: String,
        expected: &'static str,
    },
    #[error("parentheses nest more than {0} deep")]
    TooManyParentheses(usize),
    #[error(transparent)]
    Namespace(NamespaceError),
    #[error("too many errors; the first {0} are reported")]
    TooManyErrors(usize),
    #[error("namespace '{0}' is declared twice")]
    DuplicateNamespace(String),
}

impl ErrorKind {
    pub(crate) fn names_namespace(&self, namespace: &str) -> bool {
        match self {
            ErrorKind::DuplicateNamespace(name)
            | ErrorKind::Namespace(NamespaceError::UndeclaredComputedSubjectset {
                namespace: name,
                ..
            }) => name == namespace,
            ErrorKind::Name(error) => quoted_by(error) == namespace,
            _ => false,
        }
    }

    pub(crate) fn names_relation(&self, relation: &str) -> bool {
        match self {
            ErrorKind::Name(error) => quoted_by(error) == relation,
            ErrorKind::Namespace(error) => match error {
                NamespaceError::DuplicateRelation(name)
                | NamespaceError::Unconstrained(name)
                | NamespaceError::ConstrainedComputed(name)
                | NamespaceError::DanglingReference { relation: name, .. }
                | NamespaceError::DuplicateConstraint { relation: name, .. }
                | NamespaceError::UndeclaredConstraint { relation: name, .. }
                | NamespaceError::UndeclaredComputedSubjectset { relation: name, .. } => {
                    name == relation
                }
                NamespaceError::RewriteCycle { path } => {
                    path.first().is_some_and(|name| name == relation)
                }
                NamespaceError::TooDeep(_)
                | NamespaceError::TooManyProblems(_)
                | NamespaceError::RelationsMappedAlike(_)
                | NamespaceError::NamespacesMappedAlike(_) => false,
            },
            _ => false,
        }
    }
}

fn quoted_by(error: &NameError) -> &str {
    match error {
        NameError::Invalid(name) | NameError::TooLong(name, _) | NameError::Reserved(name) => name,
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Token {
    This,
    Name,
    Open,
    Close,
    Comma,
    Union,
    Intersection,
    Exclusion,
    Colon,
    Less,
    Greater,
    Unknown,
    End,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, PartialOrd, Ord)]
pub struct Place {
    pub line: usize,
    pub column: usize,
}

#[derive(Clone, Copy)]
pub(crate) struct Lexeme<'a> {
    pub(crate) token: Token,
    pub(crate) text: &'a str,
    pub(crate) place: Place,
    pub(crate) start: usize,
    pub(crate) end: usize,
}

impl Lexeme<'_> {
    fn found(&self) -> String {
        if self.text.is_empty() {
            "the end".to_owned()
        } else {
            format!("'{}'", quote(self.text))
        }
    }
}

fn refused_in_comment(c: char) -> bool {
    (c.is_control() && c != '\t')
        || matches!(
            c,
            '\u{061c}'
                | '\u{200e}'
                | '\u{200f}'
                | '\u{2028}'..='\u{202e}'
                | '\u{2066}'..='\u{2069}'
        )
}

fn ends_line(c: char, next: Option<&(usize, char)>) -> bool {
    matches!((c, next), ('\r', Some((_, '\n'))))
}

pub(crate) fn lex(text: &str, cap: usize) -> (Vec<Lexeme<'_>>, Vec<(Place, char)>) {
    let mut lexemes = Vec::new();
    let mut refused = Vec::new();
    let mut chars = text.char_indices().peekable();
    let (mut line, mut column) = (1, 0);
    while let Some((start, c)) = chars.next() {
        column += 1;
        let place = Place { line, column };
        let token = match c {
            '\n' => {
                (line, column) = (line + 1, 0);
                continue;
            }
            ' ' | '\t' => continue,
            c if ends_line(c, chars.peek()) => continue,
            '/' if matches!(chars.peek(), Some((_, '/'))) => {
                while let Some((_, c)) = chars.next_if(|&(_, c)| c != '\n') {
                    column += 1;
                    if refused_in_comment(c) && !ends_line(c, chars.peek()) && refused.len() <= cap
                    {
                        refused.push((Place { line, column }, c));
                    }
                }
                continue;
            }
            '(' => Token::Open,
            ')' => Token::Close,
            ',' => Token::Comma,
            '|' => Token::Union,
            '&' => Token::Intersection,
            '!' => Token::Exclusion,
            ':' => Token::Colon,
            '<' => Token::Less,
            '>' => Token::Greater,
            c if c.is_ascii_alphabetic() || c == '_' => {
                let mut end = start + 1;
                while let Some((at, _)) =
                    chars.next_if(|&(_, c)| c.is_ascii_alphanumeric() || c == '_')
                {
                    end = at + 1;
                    column += 1;
                }
                let text = &text[start..end];
                let token = match text {
                    "this" => Token::This,
                    _ => Token::Name,
                };
                lexemes.push(Lexeme {
                    token,
                    text,
                    place,
                    start,
                    end,
                });
                continue;
            }
            _ => Token::Unknown,
        };
        let end = start + c.len_utf8();
        lexemes.push(Lexeme {
            token,
            text: &text[start..end],
            place,
            start,
            end,
        });
    }
    lexemes.push(Lexeme {
        token: Token::End,
        text: "",
        place: Place {
            line,
            column: column + 1,
        },
        start: text.len(),
        end: text.len(),
    });
    (lexemes, refused)
}

const TERM: &str = "'this', a relation name or '('";

pub(crate) type Failure = (Option<Place>, ErrorKind);

type Node = Rewrite<RelationName>;

type NodeAndLevel = (Node, usize);

pub(crate) struct Cursor<'l, 'a> {
    pub(crate) lexemes: &'l [Lexeme<'a>],
    pub(crate) at: usize,
    end: usize,
}

impl<'l, 'a> Cursor<'l, 'a> {
    pub(crate) fn new(lexemes: &'l [Lexeme<'a>], at: usize, end: usize) -> Self {
        Self { lexemes, at, end }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "at never passes the last lexeme, which is Token::End"
    )]
    pub(crate) fn peek(&self) -> Lexeme<'a> {
        let lexeme = self.lexemes[self.at];
        if self.at == self.end {
            Lexeme {
                token: Token::End,
                ..lexeme
            }
        } else {
            lexeme
        }
    }

    pub(crate) fn next(&mut self) -> Lexeme<'a> {
        let lexeme = self.peek();
        if lexeme.token != Token::End {
            self.at += 1;
        }
        lexeme
    }
}

pub(crate) struct Parser<'l, 'a> {
    cursor: Cursor<'l, 'a>,
    groups: usize,
    depth: usize,
}

impl<'l, 'a> Parser<'l, 'a> {
    pub(crate) fn within(
        lexemes: &'l [Lexeme<'a>],
        start: usize,
        end: usize,
        depth: usize,
    ) -> Self {
        Self {
            cursor: Cursor::new(lexemes, start, end),
            groups: 0,
            depth,
        }
    }

    pub(crate) fn parse(mut self) -> Result<Rewrite<RelationName>, Failure> {
        let (rewrite, _) = self.union()?;
        let next = self.cursor.peek();
        if next.token != Token::End {
            return Err(syntax(next, "an operator or the end"));
        }
        Ok(rewrite)
    }

    fn check_level(&self, level: usize, place: Place) -> Result<usize, Failure> {
        if level > self.depth {
            let kind = ErrorKind::Namespace(NamespaceError::TooDeep(self.depth));
            return Err((Some(place), kind));
        }
        Ok(level)
    }

    fn union(&mut self) -> Result<NodeAndLevel, Failure> {
        self.run(Token::Union, Self::intersection, Rewrite::Union)
    }

    fn intersection(&mut self) -> Result<NodeAndLevel, Failure> {
        self.run(Token::Intersection, Self::exclusion, Rewrite::Intersection)
    }

    fn run(
        &mut self,
        operator: Token,
        operand: fn(&mut Self) -> Result<NodeAndLevel, Failure>,
        node: fn(NonEmpty<Rewrite<RelationName>>) -> Rewrite<RelationName>,
    ) -> Result<NodeAndLevel, Failure> {
        let (first, mut deepest) = operand(self)?;
        let place = self.cursor.peek().place;
        if self.cursor.peek().token != operator {
            return Ok((first, deepest));
        }
        let mut rest = Vec::new();
        while self.cursor.peek().token == operator {
            self.cursor.next();
            let (next, level) = operand(self)?;
            deepest = deepest.max(level);
            rest.push(next);
        }
        let level = self.check_level(deepest + 1, place)?;
        Ok((node(NonEmpty::with_rest(first, rest)), level))
    }

    fn exclusion(&mut self) -> Result<NodeAndLevel, Failure> {
        let (mut base, mut level) = self.term()?;
        while self.cursor.peek().token == Token::Exclusion {
            let operator = self.cursor.next();
            let (excluded, beside) = self.term()?;
            level = self.check_level(level.max(beside) + 1, operator.place)?;
            base = Rewrite::Exclusion(Box::new(base), Box::new(excluded));
        }
        Ok((base, level))
    }

    fn term(&mut self) -> Result<NodeAndLevel, Failure> {
        let lexeme = self.cursor.next();
        let leaf = match lexeme.token {
            Token::This => Rewrite::This,
            Token::Name => Rewrite::Computed(relation(lexeme)?),
            Token::Open if self.peek_is_fact_to() => self.fact_to()?,
            Token::Open => {
                self.groups += 1;
                if self.groups > self.depth {
                    return Err((
                        Some(lexeme.place),
                        ErrorKind::TooManyParentheses(self.depth),
                    ));
                }
                let node = self.union()?;
                self.close()?;
                self.groups -= 1;
                return Ok(node);
            }
            _ => return Err(syntax(lexeme, TERM)),
        };
        Ok((leaf, self.check_level(1, lexeme.place)?))
    }

    fn peek_is_fact_to(&self) -> bool {
        matches!(
            self.cursor.lexemes.get(self.cursor.at..self.cursor.end),
            Some([
                Lexeme {
                    token: Token::This | Token::Name,
                    ..
                },
                Lexeme {
                    token: Token::Comma,
                    ..
                },
                ..
            ])
        )
    }

    fn fact_to(&mut self) -> Result<Node, Failure> {
        let factset = self.relation()?;
        self.cursor.next();
        let computed = self.relation()?;
        self.close()?;
        Ok(Rewrite::FactTo { factset, computed })
    }

    fn relation(&mut self) -> Result<RelationName, Failure> {
        const EXPECTED: &str = "a relation name";
        let lexeme = self.cursor.next();
        match lexeme.token {
            Token::Name => relation(lexeme),
            _ => Err(syntax(lexeme, EXPECTED)),
        }
    }

    fn close(&mut self) -> Result<(), Failure> {
        const EXPECTED: &str = "')'";
        let lexeme = self.cursor.next();
        match lexeme.token {
            Token::Close => Ok(()),
            _ => Err(syntax(lexeme, EXPECTED)),
        }
    }
}

pub(crate) fn syntax(lexeme: Lexeme<'_>, expected: &'static str) -> Failure {
    let found = lexeme.found();
    (Some(lexeme.place), ErrorKind::Syntax { found, expected })
}

pub(crate) fn relation(lexeme: Lexeme<'_>) -> Result<RelationName, Failure> {
    lexeme
        .text
        .parse()
        .map_err(|error| (Some(lexeme.place), ErrorKind::Name(error)))
}
