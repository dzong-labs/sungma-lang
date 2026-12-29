mod grammar;

use std::{
    num::NonZeroUsize,
    time::{Duration, Instant},
};

use proptest::{collection::vec, prelude::*};
use sungma_lang::tdl::{
    self, DEFAULT_MAX_ERRORS, ErrorKind, Named, NamedConstraint, NamespaceDocument, Place, Refusal,
    Settings, TdlError,
};
use sungma_lang::{
    name::{
        MAX_NAMESPACE_BYTES, MAX_QUOTE_BYTES, MAX_RELATION_BYTES, NameError, NamespaceName,
        RelationName,
    },
    namespace::{Constraint, Namespace, NamespaceError, RewriteDepth},
    nonempty,
    problems::Problems,
    rewrite::Rewrite::{self, Computed, FactTo, Intersection, This, Union},
};

use grammar::{DECLARED, exclusion, fact_to, intersection, name, union};

const LARGE: usize = 2 * 1024 * 1024;

const DEEPEST: usize = RewriteDepth::MAX.levels();

type TestResult<T = ()> = Result<T, Box<dyn std::error::Error + Send + Sync>>;

fn fail(error: impl std::fmt::Display) -> TestCaseError {
    TestCaseError::fail(error.to_string())
}

fn parsed(text: &str) -> TestResult<Vec<NamespaceDocument>> {
    let parsed = tdl::parse(text).map_err(|errors| format!("refused {text:?}: {errors:?}"))?;
    Ok(parsed.namespaces)
}

fn refused(text: &str) -> TestResult<Vec<TdlError>> {
    match tdl::parse(text) {
        Err(Problems(errors)) => Ok(errors),
        Ok(documents) => Err(format!("accepted {text:?}: {documents:?}").into()),
    }
}

fn only(text: &str) -> TestResult<TdlError> {
    match <[TdlError; 1]>::try_from(refused(text)?) {
        Ok([error]) => Ok(error),
        Err(errors) => Err(format!("{text:?}: expected one error, got {errors:?}").into()),
    }
}

fn one(text: &str) -> TestResult<NamespaceDocument> {
    match <[NamespaceDocument; 1]>::try_from(parsed(text)?) {
        Ok([document]) => Ok(document),
        Err(documents) => {
            Err(format!("{text:?}: expected one namespace, got {documents:?}").into())
        }
    }
}

fn relation(name: &str) -> RelationName {
    RelationName::new_unchecked(name)
}

fn namespace_name(name: &str) -> NamespaceName {
    NamespaceName::new_unchecked(name)
}

fn names(documents: &[NamespaceDocument]) -> Vec<&str> {
    documents
        .iter()
        .map(|document| document.namespace.as_str())
        .collect()
}

fn sorted(relations: &Named) -> Vec<(RelationName, Rewrite<RelationName>)> {
    let mut relations: Vec<_> = relations
        .relations()
        .map(|(name, rewrite)| (name.clone(), rewrite.clone()))
        .collect();
    relations.sort_by(|(one, _), (other, _)| one.cmp(other));
    relations
}

fn declared(relations: &Named) -> Vec<(RelationName, Rewrite<RelationName>, Vec<NamedConstraint>)> {
    let mut declared: Vec<_> = relations
        .relations()
        .map(|(name, rewrite)| {
            let mut constraints = relations.constraints(name).to_vec();
            constraints.sort();
            (name.clone(), rewrite.clone(), constraints)
        })
        .collect();
    declared.sort_by(|(one, ..), (other, ..)| one.cmp(other));
    declared
}

fn rewrite_of(document: &NamespaceDocument, name: &str) -> TestResult<Rewrite<RelationName>> {
    let rewrite = document.relations.rewrite(&relation(name));
    Ok(rewrite
        .map(|rewrite| (**rewrite).clone())
        .ok_or("the relation is declared")?)
}

fn constraints_of(document: &NamespaceDocument, name: &str) -> Vec<String> {
    let mut constraints: Vec<_> = document
        .relations
        .constraints(&relation(name))
        .iter()
        .map(ToString::to_string)
        .collect();
    constraints.sort();
    constraints
}

fn print(documents: &[NamespaceDocument]) -> String {
    let namespaces: Vec<_> = documents
        .iter()
        .map(|document| (&document.namespace, &document.relations))
        .collect();
    tdl::print(&namespaces)
}

fn same(one: &[NamespaceDocument], other: &[NamespaceDocument]) -> bool {
    let view = |documents: &[NamespaceDocument]| {
        let mut view: Vec<_> = documents
            .iter()
            .map(|document| (document.namespace.clone(), declared(&document.relations)))
            .collect();
        view.sort_by(|(one, _), (other, _)| one.cmp(other));
        view
    };
    view(one) == view(other)
}

fn place(line: usize, column: usize) -> Option<Place> {
    Some(Place { line, column })
}

const LINE_OF_R: usize = DECLARED.len() + 2;

fn mentions_this(expression: &str) -> bool {
    expression
        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .any(|word| word == "this")
}

fn signature(expression: &str) -> &'static str {
    if mentions_this(expression) {
        "  r<@identity>: "
    } else {
        "  r: "
    }
}

fn grammar_case(expression: &str) -> String {
    let declared: String = DECLARED
        .iter()
        .map(|name| format!("  {name}<@identity>\n"))
        .collect();
    format!(
        "namespace: t\n{declared}{}{expression}",
        signature(expression)
    )
}

#[test]
fn every_valid_form_parses_to_its_tree_and_prints_canonically() -> TestResult {
    for (expression, tree, canonical) in grammar::valid() {
        let document = one(&grammar_case(expression))?;
        assert_eq!(rewrite_of(&document, "r")?, tree, "{expression}");
        let text = print(&[document]);
        let line = text
            .lines()
            .find(|line| line.starts_with("  r:") || line.starts_with("  r<"))
            .ok_or("relation r is printed")?;
        let printed = match line {
            "  r<@identity>" => "this",
            _ => line
                .get(signature(canonical).len()..)
                .ok_or("a short line")?,
        };
        assert_eq!(printed, canonical, "{expression}");
        let again = one(&grammar_case(canonical))?;
        assert_eq!(
            rewrite_of(&again, "r")?,
            tree,
            "{expression} as {canonical}"
        );
    }
    Ok(())
}

#[test]
fn every_invalid_form_is_refused_where_it_goes_wrong() -> TestResult {
    for (expression, column, found, expected) in grammar::invalid() {
        let error = only(&grammar_case(expression))?;
        assert_eq!(error.namespace.as_deref(), Some("t"), "{expression}");
        assert_eq!(error.relation.as_deref(), Some("r"), "{expression}");
        let at = place(LINE_OF_R, column + signature(expression).len());
        assert_eq!(error.place, at, "{expression}");
        assert_eq!(
            error.kind.to_string(),
            format!("expected {expected}, found {found}"),
            "{expression}"
        );
    }
    Ok(())
}

#[test]
fn a_reserved_or_overlong_name_is_refused_where_it_appears() -> TestResult {
    for (expression, column) in grammar::reserved() {
        let error = only(&grammar_case(&expression))?;
        let at = place(LINE_OF_R, column + signature(&expression).len());
        assert_eq!(error.place, at, "{expression}");
        assert!(
            matches!(
                error.kind,
                ErrorKind::Name(NameError::Reserved(_) | NameError::TooLong(..))
            ),
            "{expression}: {error}"
        );
    }
    Ok(())
}

#[test]
fn a_relation_inside_a_rewrite_ends_it() -> TestResult {
    for expression in ["a:b", "a<b"] {
        let errors = refused(&grammar_case(expression))?;
        let first = errors.first().ok_or("no error")?;
        assert_eq!(first.relation.as_deref(), Some("r"), "{expression}");
        assert_eq!(
            first.kind.to_string(),
            format!("expected {}, found 'a'", grammar::TERM),
            "{expression}"
        );
    }
    Ok(())
}

const SAMPLE: &str = "theory: sungma

// The deployment, one resource: sungma.root:sungma
namespace: root
  owner<@identity>
  admin<@identity>: this | owner
  namespace_creator<@identity, group#member>: this | admin
  group_creator<@identity, group#member>: this | admin
  operator<@identity, group#member>: this | admin
  auditor<@identity, group#member>: this | admin
  reader<@identity, group#member>: this | auditor
  writer<@identity, group#member>: this | admin
  fact_writer<@identity, group#member>: this | admin
  fact_reader<@identity, group#member>: this | fact_writer | auditor
  directory_reader<@identity, group#member>: this | auditor
  access_reader: auditor

namespace: namespace
  parent<root>
  protected<root>
  owner<@identity, group#member>: this | (parent, owner) ! (protected, owner)
  admin<@identity, group#member>: this | owner | (parent, admin) ! (protected, admin)
  writer<@identity, group#member>: this | admin | (parent, writer) ! (protected, writer)
  reader<@identity, group#member>: this | writer | fact_reader | auditor | (parent, reader)
  fact_writer<@identity, group#member>: this | admin | (parent, fact_writer) ! (protected, fact_writer)
  fact_reader<@identity, group#member>: this | fact_writer | auditor | (parent, fact_reader)
  auditor<@identity, group#member>: this | (parent, auditor)
  access_reader: admin | auditor

namespace: relation
  parent<namespace>
  writer<@identity, group#member>: this | (parent, fact_writer)
  reader<@identity, group#member>: this | writer | (parent, fact_reader)

namespace: group
  parent<root>
  owner<@identity, group#member>: this | (parent, admin)
  member<@identity, group#member>
  access_reader: owner | (parent, auditor)
";

#[test]
fn the_sample_parses_to_sungmas_four_namespaces() -> TestResult {
    let documents = parsed(SAMPLE)?;
    assert_eq!(
        names(&documents),
        [
            "sungma.root",
            "sungma.namespace",
            "sungma.relation",
            "sungma.group"
        ]
    );
    let [root, namespace, relations, _] = documents.as_slice() else {
        return Err("expected four namespaces".into());
    };
    assert_eq!(constraints_of(root, "owner"), ["@identity"]);
    assert_eq!(
        constraints_of(root, "reader"),
        ["@identity", "sungma.group#member"]
    );
    assert_eq!(rewrite_of(root, "owner")?, This);
    assert_eq!(constraints_of(root, "access_reader"), [""; 0]);
    assert_eq!(constraints_of(namespace, "parent"), ["sungma.root"]);
    assert_eq!(constraints_of(relations, "parent"), ["sungma.namespace"]);
    assert_eq!(
        rewrite_of(namespace, "owner")?,
        union(
            This,
            vec![exclusion(
                fact_to("parent", "owner"),
                fact_to("protected", "owner")
            )],
        )
    );
    let printed = print(&documents);
    assert!(
        printed.starts_with("theory: sungma\n\nnamespace: group\n"),
        "{printed}"
    );
    let again = parsed(&printed)?;
    assert!(same(&documents, &again));
    assert_eq!(print(&again), printed);
    Ok(())
}

#[test]
fn a_document_declares_at_least_one_namespace() -> TestResult {
    for text in ["", "  \n", "// only a comment", "// one\n// two\n"] {
        let error = only(text)?;
        assert!(matches!(error.kind, ErrorKind::NoNamespace), "{text:?}");
    }
    let document = one("namespace: user")?;
    assert_eq!(document.relations.relations().count(), 0);
    Ok(())
}

#[test]
fn this_is_implicit_without_a_rewrite_and_a_relation_without_constraints_is_computed() -> TestResult
{
    let document = one("namespace: t\n  owner<@identity>\n  viewer: owner\n")?;
    assert_eq!(rewrite_of(&document, "owner")?, This);
    assert_eq!(constraints_of(&document, "owner"), ["@identity"]);
    assert_eq!(rewrite_of(&document, "viewer")?, name("owner"));
    assert_eq!(constraints_of(&document, "viewer"), [""; 0]);
    let explicit = one("namespace: t\n  owner<@identity>: this\n  viewer: owner\n")?;
    assert_eq!(sorted(&explicit.relations), sorted(&document.relations));
    let error = only("namespace: t\n  owner: this\n")?;
    assert!(
        matches!(
            error.kind,
            ErrorKind::Namespace(NamespaceError::Unconstrained(_))
        ),
        "{error}"
    );
    let error = only("namespace: t\n  a<@identity>\n  owner<@identity>: a\n")?;
    assert!(
        matches!(
            error.kind,
            ErrorKind::Namespace(NamespaceError::ConstrainedComputed(_))
        ),
        "{error}"
    );
    Ok(())
}

#[test]
fn a_relation_needs_constraints_or_a_rewrite() -> TestResult {
    for (text, at, message) in [
        (
            "namespace: t\n  owner\n",
            place(2, 3),
            "expected a relation, 'namespace:', 'theory:' or the end, found 'owner'",
        ),
        (
            "namespace: t\n  owner:\n",
            place(3, 1),
            "expected 'this', a relation name or '(', found the end",
        ),
        (
            "namespace: t\n  owner<>\n",
            place(2, 9),
            "expected a constraint, found '>'",
        ),
    ] {
        let error = only(text)?;
        assert_eq!(error.place, at, "{text:?}");
        assert_eq!(error.kind.to_string(), message, "{text:?}");
    }
    Ok(())
}

#[test]
fn a_rewrite_can_start_on_the_next_line_and_wrap() -> TestResult {
    let one_line = one("namespace: t\n  a<@identity>\n  r<@identity>: this | a ! a\n")?;
    let cases = [
        "namespace: t\n  a<@identity>\n  r<@identity>:\n    this | a ! a\n",
        "namespace: t\n  a<@identity>\n  r<@identity>\n    : this\n    | a\n    ! a\n",
        "namespace: t a<@identity> r<@identity>: this | a ! a",
        "namespace:t\r\n\ta<@identity>\r\n\tr<\r\n@identity\r\n>:this|a!a",
    ];
    for text in cases {
        assert_eq!(
            sorted(&one(text)?.relations),
            sorted(&one_line.relations),
            "{text:?}"
        );
    }
    Ok(())
}

const DRIVE: &str = "theory: drive

// Files sit in folders, and a file's viewers include its folder's.
namespace: file
  owner<@identity>
  parent<@identity, folder, folder#owner>
  editor<..group#member, @identity>: this | owner
  viewer<..group#member, @identity>: (this | editor | (parent, viewer)) ! banned
  auditor<@identity>: this & viewer
  banned<@identity>

namespace: folder
  owner<@identity>
  parent<folder>
  viewer<..group#member, @identity>: (this | (parent, viewer)) ! banned
  banned<..group#member, @identity>
";

const FIXTURES: [&str; 3] = [
    include_str!("fixtures/group.theory"),
    include_str!("fixtures/folder.theory"),
    include_str!("fixtures/file.theory"),
];

#[test]
fn comments_change_nothing() -> TestResult {
    let plain = parsed(DRIVE)?;
    let commented = DRIVE
        .replace(
            "\nnamespace: folder",
            "// folders\nnamespace: folder // and more\n",
        )
        .replace(
            "  banned<@identity>\n",
            "  banned<@identity> // é \u{200d} //\n",
        )
        .replace(
            "editor<..group#member, @identity>: this | owner",
            "editor<@identity, // who\n    ..group#member>: this // first\n    | owner",
        );
    let commented = commented.replacen("theory: drive\n", "theory: drive // the drive\n", 1);
    assert!(commented.starts_with("theory: drive // the drive\n"));
    let commented = parsed(&format!("// top\n{commented}// last"))?;
    assert!(same(&plain, &commented));
    Ok(())
}

const AFTER_COMMENTED: &str = "namespace: t\n  a<@identity> // é";

#[test]
fn a_comment_refuses_controls_separators_and_text_direction() -> TestResult {
    let controls = ('\0'..='\u{9f}').filter(|&c| c.is_control() && !matches!(c, '\t' | '\n'));
    let others = [
        '\u{061c}', '\u{200e}', '\u{200f}', '\u{2028}', '\u{2029}', '\u{202a}', '\u{202b}',
        '\u{202c}', '\u{202d}', '\u{202e}', '\u{2066}', '\u{2067}', '\u{2068}', '\u{2069}',
    ];
    for c in controls.chain(others) {
        let text = format!("{AFTER_COMMENTED}{c}x\n");
        let error = only(&text)?;
        assert_eq!(error.place, place(2, 20), "{text:?}");
        assert_eq!(
            error.to_string(),
            format!(
                "line 2, column 20: a comment doesn't hold '\\u{{{:04x}}}'",
                u32::from(c)
            ),
        );
    }
    Ok(())
}

#[test]
fn a_comment_holds_every_other_character() -> TestResult {
    let neighbours = [
        '\t', ' ', '~', '\u{a0}', '\u{061b}', '\u{061d}', '\u{200b}', '\u{200c}', '\u{200d}',
        '\u{2010}', '\u{2027}', '\u{202f}', '\u{2065}', '\u{206a}', '\u{feff}',
    ];
    for c in neighbours {
        one(&format!("{AFTER_COMMENTED}{c}x\n"))?;
        one(&format!("{AFTER_COMMENTED}{c}"))?;
    }
    for words in [
        "Größe prüfen",
        "Кто может читать",
        "སུ་ཀློག་ཆོག",
        "من يمكنه القراءة",
        "\u{1f469}\u{200d}\u{1f4bb}",
    ] {
        one(&format!("// {words}\nnamespace: t // {words}\n"))?;
    }
    Ok(())
}

#[test]
fn a_carriage_return_in_a_comment_only_ends_its_line() -> TestResult {
    one("// a\tb\r\nnamespace: t //\r\n  a<@identity> // c\r\n")?;
    for (text, line, column) in [
        ("namespace: t // a\r", 1, 18),
        ("namespace: t\n//\r\r\n", 2, 3),
    ] {
        let error = only(text)?;
        assert_eq!(error.place, place(line, column), "{text:?}");
        assert_eq!(
            error.kind.to_string(),
            "a comment doesn't hold '\\u{000d}'",
            "{text:?}"
        );
    }
    Ok(())
}

#[test]
fn a_carriage_return_without_a_line_feed_is_refused() -> TestResult {
    for (text, line, column, message) in [
        (
            "namespace: t\n  ed\ritor<@identity>\n",
            2,
            3,
            "'ed\\u{000d}itor' is not a valid name",
        ),
        (
            "namespace: t\n  a<@identity,\r group#member>\n",
            2,
            15,
            "'\\u{000d}' is not a valid name",
        ),
        (
            "\rnamespace: t\n  a<@identity>\n",
            1,
            1,
            "expected 'namespace:', 'theory:' or the end, found '\\u{000d}'",
        ),
        (
            "namespace: t\n  a<@identity>\r",
            2,
            15,
            "expected ':', a relation, 'namespace:', 'theory:' or the end, found '\\u{000d}'",
        ),
        (
            "namespace: t\n  a<@identity>\r\r\n",
            2,
            15,
            "expected ':', a relation, 'namespace:', 'theory:' or the end, found '\\u{000d}'",
        ),
    ] {
        let error = only(text)?;
        assert_eq!(error.place, place(line, column), "{text:?}: {error}");
        assert_eq!(error.kind.to_string(), message, "{text:?}");
    }
    Ok(())
}

#[test]
fn a_carriage_return_cant_write_a_comment_over_a_rule() -> TestResult {
    let error = only(
        "namespace: t\n  editor<@identity>\n  everyone<@identity>\n  viewer: editor | everyone\r// viewer: editor\n",
    )?;
    assert_eq!(
        error.to_string(),
        "line 4, column 28: namespace 't', relation 'viewer': expected an operator or the end, found '\\u{000d}'"
    );
    Ok(())
}

#[test]
fn a_comment_cant_show_as_another_rule() -> TestResult {
    for (comment, column) in [
        ("// the usual\r ! banned", 30),
        ("// the usual\u{2028} ! banned", 30),
        ("// \u{202e}dennab ! ", 21),
    ] {
        let text = format!(
            "namespace: t\n  editor<@identity>\n  banned<@identity>\n  viewer: editor {comment}\n"
        );
        let error = only(&text)?;
        assert_eq!(error.place, place(4, column), "{text:?}: {error}");
        assert!(
            matches!(error.kind, ErrorKind::CommentCharacter(_)),
            "{text:?}: {error}"
        );
    }
    Ok(())
}

#[test]
fn what_isnt_in_the_grammar_is_refused() -> TestResult {
    let cases = [
        ("namespace: t\n  r: \"this\"", 2, 6, "'\"'"),
        ("namespace: t\n  r: 'this'", 2, 6, "'''"),
        ("namespace: t\n  r: 1", 2, 6, "'1'"),
        ("namespace: t\n  r<@identity>: this # comment", 2, 22, "'#'"),
        ("namespace: t\n  r<@identity>: this / comment", 2, 22, "'/'"),
        ("namespace: t\n  r<@identity> / comment", 2, 16, "'/'"),
        ("namespace: t\n  r: é", 2, 6, "'é'"),
        ("namespace: t\n  r: \0", 2, 6, "'\\u{0000}'"),
        ("namespace: t\n  r = this", 2, 3, "'r'"),
        ("namespace: t\n  r: a\\u0041", 2, 7, "'\\'"),
        ("# t\nnamespace: t", 1, 1, "'#'"),
        ("namespace: t\n  # r<@identity>", 2, 3, "'#'"),
        (
            "namespace: t\n  r<@identity>: this\u{feff}",
            2,
            21,
            "'\\u{feff}'",
        ),
    ];
    for (text, line, column, found) in cases {
        let error = only(text)?;
        assert_eq!(error.place, place(line, column), "{text:?}: {error}");
        assert!(
            error.kind.to_string().ends_with(&format!("found {found}")),
            "{text:?}: {error}"
        );
    }
    Ok(())
}

#[test]
fn a_byte_order_mark_is_refused() -> TestResult {
    let error = only("\u{feff}namespace: t\n")?;
    assert!(matches!(error.kind, ErrorKind::ByteOrderMark), "{error}");
    assert_eq!(error.place, None);
    assert_eq!(
        error.to_string(),
        "a document doesn't start with a byte-order mark"
    );
    Ok(())
}

#[test]
fn a_rewrite_left_open_doesnt_swallow_what_comes_next() -> TestResult {
    for text in [
        "namespace: a\n  r<@identity>: this |\nnamespace: b\n  r<@identity>",
        "namespace: a\n  r<@identity>: this |\n  b<@identity>\n  c: b",
        "namespace: a\n  r<@identity>: this !\n  s<@identity>: this",
        "namespace: a\n  r<@identity>: this |\ntheory: t\nnamespace: b\n",
        "namespace: x\n  b<@identity>\n  r: (b\n  a<@identity>\n  c: a\n",
        "namespace: x\n  b<@identity>\n  r: (b,\n  a<@identity>\n  c: a\n",
    ] {
        let error = only(text)?;
        assert_eq!(error.relation.as_deref(), Some("r"), "{text:?}");
    }
    Ok(())
}

#[test]
fn a_missing_name_doesnt_take_what_comes_next() -> TestResult {
    for (text, found) in [
        ("theory:\nnamespace: x\n  a<@identity>\n", "'namespace'"),
        ("namespace:\n  owner<@identity>\n", "'owner'"),
        ("namespace:\n  owner: a\n  a<@identity>\n", "'owner'"),
        ("namespace:\nnamespace: x\n", "'namespace'"),
    ] {
        let error = only(text)?;
        assert!(
            error.kind.to_string().ends_with(&format!("found {found}")),
            "{text:?}: {error}"
        );
    }
    let errors = refused("namespace: !\nnamespace: !\n")?;
    assert!(
        errors
            .iter()
            .all(|error| !matches!(error.kind, ErrorKind::DuplicateNamespace(_))),
        "{errors:?}"
    );
    Ok(())
}

#[test]
fn one_bad_namespace_refuses_the_document() -> TestResult {
    let text = format!("{DRIVE}\nnamespace: other\n  r: undeclared\n");
    let error = only(&text)?;
    assert_eq!(error.namespace.as_deref(), Some("drive.other"));
    assert_eq!(error.relation.as_deref(), Some("r"));
    assert_eq!(error.place, place(19, 3));
    assert!(
        matches!(
            error.kind,
            ErrorKind::Namespace(NamespaceError::DanglingReference { .. })
        ),
        "{error}"
    );
    Ok(())
}

#[test]
fn relations_belong_to_a_namespace() -> TestResult {
    let error = only("theory: t\n  r<@identity>\nnamespace: n\n")?;
    assert_eq!(error.namespace, None);
    assert_eq!(error.place, place(2, 3));
    assert_eq!(
        error.kind.to_string(),
        "expected 'namespace:', 'theory:' or the end, found 'r'"
    );
    Ok(())
}

#[test]
fn a_namespace_declared_twice_is_refused() -> TestResult {
    for text in [
        "namespace: a\nnamespace: b\nnamespace: a\n",
        "theory: t\nnamespace: a\nnamespace: a\n",
        "namespace: t.a.b\ntheory: t\nnamespace: a.b\n",
        "namespace: t.a\ntheory: t\nnamespace: a\n",
        "theory: t\nnamespace: a\ntheory: u\nnamespace: b\ntheory: t\nnamespace: a\n",
    ] {
        let errors = refused(text)?;
        let error = errors.last().ok_or("an error")?;
        assert_eq!(errors.len(), 1, "{text:?}: {errors:?}");
        assert!(
            matches!(error.kind, ErrorKind::DuplicateNamespace(_)),
            "{text:?}: {error}"
        );
    }
    Ok(())
}

#[test]
fn namespace_checks_apply_to_each_namespace() -> TestResult {
    let errors =
        refused("namespace: a\n  r: s\n  s: r\nnamespace: b\n  r<@identity>\n  r<@identity>\n")?;
    assert_eq!(errors.len(), 2, "{errors:?}");
    let [cycle, duplicate] = errors.as_slice() else {
        return Err("expected two errors".into());
    };
    assert_eq!(cycle.namespace.as_deref(), Some("a"));
    assert!(matches!(
        cycle.kind,
        ErrorKind::Namespace(NamespaceError::RewriteCycle { .. })
    ));
    assert_eq!(duplicate.namespace.as_deref(), Some("b"));
    assert_eq!(duplicate.place, place(6, 3));
    assert!(matches!(
        duplicate.kind,
        ErrorKind::Namespace(NamespaceError::DuplicateRelation(_))
    ));
    Ok(())
}

#[test]
fn a_reference_to_another_namespace_isnt_checked() -> TestResult {
    for text in [
        "namespace: a
  r<b#m>
namespace: b
  m<@identity>
",
        "namespace: b
  m<@identity>
namespace: a
  r<b#m>
",
        "namespace: a
  p<b>
  v: (p, m)
namespace: b
  m<@identity>
",
        "theory: t
namespace: a
  r<b#m>
namespace: b
  m<@identity>
",
        "namespace: a
  r<b#x>
namespace: b
  m<@identity>
",
        "namespace: b
  m<@identity>
namespace: a
  p<b, @identity>
  v: (p, x)
",
        "theory: t
namespace: a
  r<b#x>
  p<b>
  v: (p, x)
namespace: b
",
        "namespace: a
  r<elsewhere#x>
  p<elsewhere>
  v: (p, x)
",
    ] {
        parsed(text)?;
    }
    parsed(
        "theory: t
namespace: a
  r<..a#x>
",
    )?;
    Ok(())
}

#[test]
fn a_reference_to_its_own_namespace_is_checked() -> TestResult {
    let error = only(
        "namespace: a
  r<a#x>
namespace: b
  x<@identity>
",
    )?;
    assert_eq!(error.namespace.as_deref(), Some("a"));
    assert_eq!(error.relation.as_deref(), Some("r"));
    assert_eq!(error.place, place(2, 3));
    assert_eq!(
        error.kind.to_string(),
        "relation 'r' has constraint 'a#x', whose namespace doesn't declare its relation"
    );
    let error = only(
        "theory: t
namespace: folder
  parent<folder>
  v: (parent, viewer)
",
    )?;
    assert_eq!(error.namespace.as_deref(), Some("t.folder"));
    assert_eq!(error.relation.as_deref(), Some("v"));
    assert_eq!(error.place, place(4, 3));
    assert_eq!(
        error.kind.to_string(),
        "relation 'v': a factset allows namespace 't.folder', which doesn't declare computed subjectset 'viewer'"
    );
    let error = only(
        "namespace: a
  p<a, b>
  v: (p, x)
",
    )?;
    assert_eq!(
        error.kind.to_string(),
        "relation 'v': a factset allows namespace 'a', which doesn't declare computed subjectset 'x'"
    );
    parsed(
        "namespace: a
  p<a, b>
  x<@identity>
  v: (p, x)
",
    )?;
    Ok(())
}

fn references_of(document: &NamespaceDocument) -> Vec<String> {
    document
        .references()
        .iter()
        .map(ToString::to_string)
        .collect()
}

#[test]
fn each_namespace_lists_its_references_to_others_once() -> TestResult {
    let documents = parsed(
        "theory: drive
namespace: file
  owner<@identity, ..group#member, file#owner>
  parent<folder, file, ..io.dir>
  editor<..group#member, ..group, @identity>: this | owner
  viewer: editor | (parent, viewer) | (parent, owner) ! (parent, viewer)
namespace: folder
  parent<folder>
  viewer<@identity>: this | (parent, viewer)
",
    )?;
    let [file, folder] = documents.as_slice() else {
        return Err("expected two namespaces".into());
    };
    assert_eq!(
        references_of(file),
        ["group#member", "drive.folder", "io.dir", "group"]
    );
    assert!(folder.references().is_empty());
    let document = one("namespace: user
")?;
    assert!(document.references().is_empty());
    let document = one("theory: t
namespace: a
  r<b#m>
  p<b>
")?;
    assert_eq!(
        document.references(),
        [
            tdl::Reference {
                namespace: namespace_name("t.b"),
                relation: Some(relation("m")),
            },
            tdl::Reference {
                namespace: namespace_name("t.b"),
                relation: None,
            },
        ]
    );
    Ok(())
}

#[test]
fn a_factset_declared_twice_is_read_from_its_first_declaration() -> TestResult {
    assert_eq!(
        messages(
            "namespace: a
  p<b>
  p<a>
  v: (p, x)
"
        )?,
        ["line 3, column 3: namespace 'a': relation 'p' is declared more than once"]
    );
    Ok(())
}

#[test]
fn a_computed_subjectset_in_another_namespace_is_not_a_reference() -> TestResult {
    let document = one("namespace: file
  parent<folder>
  viewer: (parent, viewer) | (parent, anything)
")?;
    assert_eq!(references_of(&document), ["folder"]);
    let own = namespace_name("file");
    let problems = document
        .relations
        .references(&own, |_, _| Some(false), NonZeroUsize::MAX);
    assert!(problems.is_empty());
    Ok(())
}

#[test]
fn fact_tos_are_found_in_a_rewrite_of_any_depth() {
    let mut rewrite = FactTo {
        factset: relation("p"),
        computed: relation("v"),
    };
    for _ in 1..100_000 {
        rewrite = exclusion(This, rewrite);
    }
    let found: Vec<_> = rewrite.fact_tos().collect();
    assert_eq!(found, [(&relation("p"), &relation("v"))]);
}

#[test]
fn a_computed_subjectset_read_many_times_is_reported_once() -> TestResult {
    let errors = refused(
        "namespace: a
  p<a, a#v, b>
  q<a>
  v: (p, x) | (p, x) | (q, x)
  w: (p, x) | (p, x)
",
    )?;
    let found: Vec<_> = errors
        .iter()
        .map(|error| (error.relation.as_deref(), error.kind.to_string()))
        .collect();
    let undeclared = |relation| {
        format!(
            "relation '{relation}': a factset allows namespace 'a', which doesn't declare computed subjectset 'x'"
        )
    };
    assert_eq!(
        found,
        [(Some("v"), undeclared("v")), (Some("w"), undeclared("w"))]
    );
    Ok(())
}

type Warned = (usize, usize, Option<String>, String);

fn warnings(text: &str) -> TestResult<Vec<Warned>> {
    let parsed = tdl::parse(text).map_err(|errors| format!("refused {text:?}: {errors:?}"))?;
    Ok(parsed
        .warnings
        .into_iter()
        .map(|warning| {
            let Place { line, column } = warning.place;
            (line, column, warning.namespace, warning.kind.to_string())
        })
        .collect())
}

#[test]
fn each_warning_is_given_where_it_should_be() -> TestResult {
    let text = "theory: drive
namespace: file
  owner<@identity, grop#member, folder, ..io.dir>
namespace: folder
  parent<folder, file#owner>
namespace: user
theory: io
namespace: dir
  r<@identity>
theory: drive
namespace: empty
";
    let found = warnings(text)?;
    let at = |line, column, namespace: &str, message: &str| {
        (line, column, Some(namespace.to_owned()), message.to_owned())
    };
    assert_eq!(
        found,
        [
            at(
                3,
                20,
                "drive.file",
                "a constraint names namespace 'drive.grop', which isn't in the document; '..' before it marks a namespace outside",
            ),
            at(
                6,
                1,
                "drive.user",
                "namespace 'drive.user' declares no relations"
            ),
            (
                10,
                1,
                None,
                "theory 'drive' opens more than one section".to_owned()
            ),
            at(
                11,
                1,
                "drive.empty",
                "namespace 'drive.empty' declares no relations"
            ),
        ]
    );
    assert_eq!(
        warnings("namespace: a\n  r<@identity, ..a#r, ..b>\n")?,
        [
            (
                2,
                16,
                Some("a".to_owned()),
                "'..' outside any theory changes nothing".to_owned()
            ),
            (
                2,
                23,
                Some("a".to_owned()),
                "'..' outside any theory changes nothing".to_owned()
            ),
        ]
    );
    let warning = tdl::parse("namespace: a\n")?
        .warnings
        .into_iter()
        .next()
        .ok_or("no warning")?;
    assert_eq!(warning.namespace.as_deref(), Some("a"));
    assert_eq!(
        warning.to_string(),
        "line 1, column 1: namespace 'a' declares no relations"
    );
    let shown: Vec<_> = tdl::parse("namespace: a\n  r<b, ..c>\n")?
        .warnings
        .iter()
        .map(ToString::to_string)
        .collect();
    assert_eq!(
        shown,
        [
            "line 2, column 5: namespace 'a': a constraint names namespace 'b', which isn't in the document; '..' before it marks a namespace outside",
            "line 2, column 8: namespace 'a': '..' outside any theory changes nothing",
        ]
    );
    refused("namespace: a\nnamespace: b\n  r: x\n")?;
    assert!(warnings(DRIVE)?.is_empty());
    assert!(warnings(SAMPLE)?.is_empty());
    assert!(warnings("namespace: a\n  r<@identity, a, a#r>\n")?.is_empty());
    Ok(())
}

#[test]
fn a_constraint_written_with_dots_doesnt_warn() -> TestResult {
    for text in [
        "theory: t\nnamespace: a\n  r<..b, ..c#m, ..t.a#r>\n",
        "theory: t\nnamespace: a\n  r<..t.a, @identity>\nnamespace: b\n  r<..t.a#r>\n",
    ] {
        assert!(warnings(text)?.is_empty(), "{text}");
    }
    Ok(())
}

#[test]
fn the_theory_prefixes_every_name_in_headers_and_constraints() -> TestResult {
    let document = one(
        "theory: t\nnamespace: a\n  r<@identity, b, b#s, t.c, t.c#s, u.d, u.d#s>: this | s\n  s<@identity>\n",
    )?;
    assert_eq!(document.namespace.as_str(), "t.a");
    assert_eq!(
        constraints_of(&document, "r"),
        [
            "@identity",
            "t.b",
            "t.b#s",
            "t.t.c",
            "t.t.c#s",
            "t.u.d",
            "t.u.d#s"
        ]
    );
    assert_eq!(rewrite_of(&document, "r")?, union(This, vec![name("s")]));
    let documents = parsed("theory: t\nnamespace: c.d\nnamespace: e\nnamespace: t.f\n")?;
    assert_eq!(names(&documents), ["t.c.d", "t.e", "t.t.f"]);
    Ok(())
}

#[test]
fn a_document_of_plain_namespaces_and_theories_resolves_each_name() -> TestResult {
    let text = "namespace: a
  r<@identity>
namespace: b
  r<@identity>

theory: c

namespace: d
  r<@identity>

theory: x

namespace: y.z
  r<@identity>
";
    let documents = parsed(text)?;
    assert_eq!(names(&documents), ["a", "b", "c.d", "x.y.z"]);
    let mut shuffled = parsed(text)?;
    shuffled.reverse();
    shuffled.swap(2, 3);
    assert_eq!(names(&shuffled), ["x.y.z", "c.d", "a", "b"]);
    assert_eq!(print(&shuffled), text);
    Ok(())
}

#[test]
fn dots_before_a_constraint_name_it_outside_the_theory() -> TestResult {
    let document = one(
        "theory: drive\nnamespace: folder\n  r<file, ..file, ..io.file#owner, ..drive.x#owner, file#owner, drive.file>\n",
    )?;
    assert_eq!(document.namespace.as_str(), "drive.folder");
    assert_eq!(
        constraints_of(&document, "r"),
        [
            "drive.drive.file",
            "drive.file",
            "drive.file#owner",
            "drive.x#owner",
            "file",
            "io.file#owner",
        ]
    );
    let document = one("namespace: a\n  r<..file, ..io.file#owner>\n")?;
    assert_eq!(constraints_of(&document, "r"), ["file", "io.file#owner"]);
    assert_eq!(
        tdl::constraint("..io.file#owner"),
        tdl::constraint("io.file#owner")
    );
    for (text, quoted) in [
        ("theory: t\nnamespace: a\n  r<a..b>\n", "a..b"),
        ("theory: t\nnamespace: a\n  r<...b>\n", "...b"),
        ("theory: t\nnamespace: a\n  r<..b.>\n", "..b."),
        ("theory: t\nnamespace: a\n  r<..>\n", ".."),
        ("theory: t\nnamespace: a\n  r<..@identity>\n", "..@identity"),
        ("theory: t\nnamespace: a\n  r<b#..c>\n", "b#..c"),
        ("theory: t\nnamespace: a\n  r<.. b>\n", ".."),
    ] {
        let error = only(text)?;
        assert_eq!(error.place, place(3, 5), "{text:?}: {error}");
        assert!(error.to_string().contains(quoted), "{text:?}: {error}");
    }
    for text in ["namespace: ..a\n", "theory: t\nnamespace: ..a\n"] {
        let error = only(text)?;
        assert!(
            matches!(error.kind, ErrorKind::Name(NameError::Invalid(_))),
            "{text:?}: {error}"
        );
        assert_eq!(error.place, place(text.lines().count(), 12), "{text:?}");
    }
    assert!(matches!(
        only("theory: ..t\nnamespace: a\n")?.kind,
        ErrorKind::DottedTheory(_)
    ));
    Ok(())
}

#[test]
fn a_rewrite_ends_at_the_next_theory_line() -> TestResult {
    let documents = parsed(
        "namespace: a\n  r<@identity>: this |\n    s\n  s<@identity>\ntheory: t\nnamespace: b\n  s<@identity>: this\ntheory: u\nnamespace: c\n",
    )?;
    assert_eq!(names(&documents), ["a", "t.b", "u.c"]);
    let [a, b, _] = documents.as_slice() else {
        return Err("expected three namespaces".into());
    };
    assert_eq!(rewrite_of(a, "r")?, union(This, vec![name("s")]));
    assert_eq!(rewrite_of(b, "s")?, This);
    let error = only("namespace: a\n  r<@identity>: this |\ntheory: t\nnamespace: b\n")?;
    assert_eq!(error.place, place(3, 1));
    assert!(error.to_string().contains("found 'theory'"), "{error}");
    Ok(())
}

#[test]
fn each_theory_line_holds_until_the_next() -> TestResult {
    let documents = parsed(
        "namespace: a\n  r<b>\nnamespace: x.b\ntheory: t\nnamespace: a\n  r<b>\ntheory: u\nnamespace: a\n  r<b>\nnamespace: b\n",
    )?;
    assert_eq!(names(&documents), ["a", "x.b", "t.a", "u.a", "u.b"]);
    let constraints: Vec<_> = documents
        .iter()
        .filter(|document| document.namespace.as_str().ends_with('a'))
        .map(|document| constraints_of(document, "r"))
        .collect();
    assert_eq!(constraints, [["b"], ["t.b"], ["u.b"]]);
    Ok(())
}

#[test]
fn a_theory_name_is_one_name() -> TestResult {
    let error = only("theory: a.b\nnamespace: c\nnamespace: d\n")?;
    assert_eq!(error.place, place(1, 9));
    assert_eq!(
        error.kind.to_string(),
        "theory 'a.b' isn't one name: a theory name has no dot"
    );
    for (text, at) in [
        ("theory: 1a\nnamespace: c\n", place(1, 9)),
        ("theory: a-b\nnamespace: c\n  r<d>\n", place(1, 9)),
        ("theory: a b\nnamespace: c\n", place(1, 11)),
    ] {
        let error = only(text)?;
        assert_eq!(error.place, at, "{text:?}: {error}");
    }
    let error = refused("theory: a..b\nnamespace: 1c\n")?;
    assert_eq!(error.len(), 2, "{error:?}");
    let second = error.get(1).ok_or("one error")?;
    assert_eq!(second.place, place(2, 12));
    Ok(())
}

#[test]
fn a_theory_declares_at_least_one_namespace() -> TestResult {
    for (text, line) in [
        ("theory: t\n", 1),
        ("theory: t\n// nothing\ntheory: u\nnamespace: a\n", 1),
        ("namespace: a\ntheory: t\n", 2),
    ] {
        let error = only(text)?;
        assert_eq!(error.place, place(line, 1), "{text:?}");
        assert_eq!(
            error.kind.to_string(),
            "theory 't' declares no namespace",
            "{text:?}"
        );
    }
    Ok(())
}

#[test]
fn identity_is_a_sigil_so_it_names_namespaces() -> TestResult {
    let documents = parsed(
        "namespace: identity
  owner<@identity, identity, identity#owner>
theory: identity
namespace: identity
",
    )?;
    assert_eq!(names(&documents), ["identity", "identity.identity"]);
    assert_eq!(
        constraints_of(documents.first().ok_or("no namespace")?, "owner"),
        ["@identity", "identity", "identity#owner"]
    );
    for (text, message) in [
        (
            "namespace: t
  r<@identity#member>
",
            "'@identity#member' is not a valid name",
        ),
        (
            "namespace: t
  r<@other>
",
            "'@other' is not a valid name",
        ),
        (
            "namespace: t
  r<@ identity>
",
            "'@' is not a valid name",
        ),
    ] {
        let error = only(text)?;
        assert_eq!(error.place, place(2, 5), "{text:?}");
        assert!(error.to_string().ends_with(message), "{text:?}: {error}");
    }
    Ok(())
}

#[test]
fn names_follow_the_grammar() -> TestResult {
    for text in [
        "namespace: .a",
        "namespace: a.",
        "namespace: a..b",
        "namespace: a.1b",
        "namespace: 1a",
        "namespace: my-ns",
        "namespace: a\"b",
        "namespace: a#b",
    ] {
        let error = refused(text)?.into_iter().next().ok_or("no error")?;
        assert_eq!(error.place, place(1, 12), "{text:?}: {error}");
        assert!(
            matches!(error.kind, ErrorKind::Name(NameError::Invalid(_))),
            "{text:?}: {error}"
        );
    }
    for constraint in [
        ".a", "a.", "a..b", "a.1b", "a#", "#a", "a#b#c", "a#1", "a\u{7}",
    ] {
        let text = format!("namespace: t\n  r<{constraint}>\n");
        let error = only(&text)?;
        assert_eq!(error.place, place(2, 5), "{text:?}");
        assert!(
            matches!(error.kind, ErrorKind::Name(NameError::Invalid(_))),
            "{text:?}: {error}"
        );
    }
    let error = only("namespace: a .b")?;
    assert_eq!(error.place, place(1, 14));
    let error = only("namespace: t\n  r<a #b>\n")?;
    assert_eq!(error.kind.to_string(), "expected ',' or '>', found '#'");
    Ok(())
}

#[test]
fn checked_names_refuse_a_colon() -> TestResult {
    for name in ["a:b", ":a", "a:"] {
        assert!(name.parse::<NamespaceName>().is_err(), "{name:?}");
        assert!(name.parse::<RelationName>().is_err(), "{name:?}");
        assert!(tdl::constraint(name).is_err(), "{name:?}");
        assert!(tdl::constraint(&format!("t#{name}")).is_err(), "{name:?}");
    }
    for text in [
        "namespace: a:b\n",
        "theory: t\nnamespace: a:b\n",
        "theory: a:b\nnamespace: c\n",
        "namespace: t\n  r:s<@identity>\n",
        "namespace: t\n  r<a:b>\n",
        "namespace: t\n  r<t#a:b>\n",
    ] {
        refused(text)?;
    }
    Ok(())
}

#[test]
fn a_malformed_relation_name_is_refused_whole() -> TestResult {
    for (written, tail) in [
        ("my-rel", "rel"),
        ("owner#x", "x"),
        ("a.b", "b"),
        ("x@y", "y"),
    ] {
        for text in [
            format!("namespace: t\n  {written}<@identity>\n"),
            format!("namespace: t\n  {written}<@identity>\n  {tail}<@identity>\n"),
            format!("namespace: t\n  v<@identity>: this\n  {written}: v\n  {tail}: v\n"),
        ] {
            let error = only(&text)?;
            assert_eq!(
                error.place,
                place(2 + text.matches("v<").count(), 3),
                "{text:?}"
            );
            assert_eq!(
                error.kind.to_string(),
                format!("'{written}' is not a valid name"),
                "{text:?}"
            );
            assert_eq!(error.relation.as_deref(), Some(written), "{text:?}");
        }
    }
    Ok(())
}

#[test]
fn names_are_case_sensitive() -> TestResult {
    let document = one("namespace: t\n  a<@identity>\n  A<@identity>\n  r: a | A\n")?;
    assert_eq!(document.relations.relations().count(), 3);
    assert_eq!(names(&parsed("namespace: T\nnamespace: t\n")?), ["T", "t"]);
    Ok(())
}

#[test]
fn keywords_arent_relation_names_but_name_namespaces() -> TestResult {
    for (text, name) in [
        ("namespace: t\n  theory<@identity>\n", "theory"),
        ("namespace: t\n  a<@identity>\n  Theory: a\n", "Theory"),
        (
            "namespace: t\n  a<@identity>\n  Namespace: a\n",
            "Namespace",
        ),
        ("namespace: t\n  THEORY<@identity>\n", "THEORY"),
        ("namespace: t\n  This<@identity>\n", "This"),
        ("namespace: t\n  this<@identity>\n", "this"),
        ("namespace: t\n  a<@identity>\n  r: a | theory\n", "theory"),
        ("namespace: t\n  r<t#namespace>\n", "namespace"),
    ] {
        let error = only(text)?;
        assert!(
            matches!(error.kind, ErrorKind::Name(NameError::Reserved(_))),
            "{text}: {error}"
        );
        assert!(error.to_string().contains(name), "{error}");
    }
    let documents = parsed(
        "theory: sungma\nnamespace: namespace\n  parent<theory, namespace#parent>\nnamespace: theory\n",
    )?;
    assert_eq!(names(&documents), ["sungma.namespace", "sungma.theory"]);
    assert_eq!(
        constraints_of(documents.first().ok_or("no namespace")?, "parent"),
        ["sungma.namespace#parent", "sungma.theory"]
    );
    let documents = parsed("theory: namespace\nnamespace: theory\n")?;
    assert_eq!(names(&documents), ["namespace.theory"]);
    Ok(())
}

#[test]
fn this_is_reserved_as_a_namespace_segment_and_a_theory_name() -> TestResult {
    for (text, name) in [
        (
            "namespace: this
",
            "this",
        ),
        (
            "namespace: THIS
",
            "THIS",
        ),
        (
            "namespace: a.this
",
            "a.this",
        ),
        (
            "namespace: This.a
",
            "This.a",
        ),
        (
            "theory: this
namespace: a
",
            "this",
        ),
        (
            "theory: tHis
namespace: a
",
            "tHis",
        ),
        (
            "theory: t
namespace: this
",
            "t.this",
        ),
        (
            "namespace: a
  r<this>
",
            "this",
        ),
        (
            "namespace: a
  r<This#member>
",
            "This",
        ),
        (
            "namespace: a
  r<b.THIS>
",
            "b.THIS",
        ),
        (
            "theory: t
namespace: a
  r<this>
",
            "t.this",
        ),
        (
            "theory: t
namespace: a
  r<..this>
",
            "this",
        ),
    ] {
        let error = only(text)?;
        assert!(
            matches!(error.kind, ErrorKind::Name(NameError::Reserved(_))),
            "{text}: {error}"
        );
        assert!(error.to_string().contains(&format!("'{name}'")), "{error}");
    }
    let documents = parsed(
        "theory: these
namespace: thisone
  r<this_, a.This1>
",
    )?;
    assert_eq!(names(&documents), ["these.thisone"]);
    Ok(())
}

#[test]
fn the_parser_reads_sungma_s_own_namespaces() -> TestResult {
    let documents = parsed("namespace: sungma.audit\ntheory: sungma\nnamespace: root\n")?;
    assert_eq!(names(&documents), ["sungma.audit", "sungma.root"]);
    Ok(())
}

#[test]
fn each_check_refuses_what_it_should() -> TestResult {
    for (text, check) in [
        (
            "namespace: t\n  r<@identity>\n  r<@identity>\n",
            "is declared more than once",
        ),
        ("namespace: t\n  r: x\n", "references 'x'"),
        ("namespace: t\n  r: (x, y)\n", "references 'x'"),
        (
            "namespace: t\n  r: this\n",
            "reads 'this' and declares no constraints",
        ),
        (
            "namespace: t\n  a<@identity>\n  r<@identity>: a\n",
            "doesn't read 'this'",
        ),
        (
            "namespace: t\n  r<t#x>\n",
            "whose namespace doesn't declare its relation",
        ),
        (
            "namespace: t\n  p<t>\n  r: (p, x)\n",
            "namespace 't', which doesn't declare computed subjectset 'x'",
        ),
        (
            "namespace: t\n  a: b\n  b: a\n",
            "rewrite cycle: a -> b -> a",
        ),
        (
            "namespace: t\n  r<@identity>: this ! r\n",
            "rewrite cycle: r -> r",
        ),
        (
            "namespace: t\n  r<@identity, @identity>\n",
            "declares constraint '@identity' more than once",
        ),
    ] {
        let error = only(text)?;
        assert!(
            matches!(error.kind, ErrorKind::Namespace(_)),
            "{text:?}: {error}"
        );
        assert!(error.to_string().contains(check), "{text:?}: {error}");
    }
    parsed("namespace: folder\n  parent<folder>\n  viewer<@identity>: this | (parent, viewer)\n")?;
    parsed("namespace: t\n  a<@identity>\n  b: a\n  c: a | b\n")?;
    Ok(())
}

#[test]
fn a_dangling_target_is_reported_once_per_relation_that_names_it() -> TestResult {
    let errors = refused("namespace: t\n  a: x | x\n  b<@identity>: this | x & (x, y)\n")?;
    let relations: Vec<_> = errors.iter().map(|e| e.relation.as_deref()).collect();
    assert_eq!(relations, [Some("a"), Some("b")], "{errors:?}");
    let error = errors.get(1).ok_or("one error")?;
    assert_eq!(error.place, place(3, 3));
    Ok(())
}

#[test]
fn relations_that_reach_each_other_are_one_cycle() -> TestResult {
    let error = only("namespace: t\n  a: b\n  b: c | a\n  c: a\n")?;
    assert_eq!(error.relation.as_deref(), Some("a"));
    let ErrorKind::Namespace(NamespaceError::RewriteCycle { path, .. }) = error.kind else {
        return Err(format!("expected a cycle, got {error}").into());
    };
    assert_eq!(path, ["a", "b", "a"]);
    Ok(())
}

#[test]
fn a_long_cycle_names_every_relation_on_its_path() -> TestResult {
    let count = 20;
    let ring: String = (0..count)
        .map(|i| format!("  r{i}: r{}\n", (i + 1) % count))
        .collect();
    let error = only(&format!("namespace: t\n{ring}"))?;
    let ErrorKind::Namespace(NamespaceError::RewriteCycle { path }) = error.kind else {
        return Err(format!("expected a cycle, got {error}").into());
    };
    let every: Vec<_> = (0..count).chain([0]).map(|i| format!("r{i}")).collect();
    assert_eq!(path, every);
    Ok(())
}

#[test]
fn a_constraint_list_can_wrap_and_holds_any_number_of_constraints() -> TestResult {
    let wrapped = one("namespace: t\n  owner<@identity,\n    group#member,\n    folder>\n")?;
    assert_eq!(
        constraints_of(&wrapped, "owner"),
        ["@identity", "folder", "group#member"]
    );
    let many: Vec<_> = (0..100).map(|i| format!("n{i}")).collect();
    let document = one(&format!("namespace: t\n  owner<{}>\n", many.join(", ")))?;
    assert_eq!(constraints_of(&document, "owner").len(), 100);
    Ok(())
}

#[test]
fn a_malformed_constraint_list_is_one_error_where_it_goes_wrong() -> TestResult {
    for (text, line, column, message) in [
        (
            "namespace: t\n  owner<@identity,\n",
            3,
            1,
            "expected a constraint, found the end",
        ),
        (
            "namespace: t\n  owner<, @identity>\n",
            2,
            9,
            "expected a constraint, found ','",
        ),
        (
            "namespace: t\n  owner<@identity, >\n",
            2,
            20,
            "expected a constraint, found '>'",
        ),
        (
            "namespace: t\n  owner<(a)>\n",
            2,
            9,
            "expected a constraint, found '('",
        ),
        (
            "namespace: t\n  owner<a b>\n",
            2,
            11,
            "expected ',' or '>', found 'b'",
        ),
        (
            "namespace: t\n  owner<a\n  viewer<@identity>\n",
            3,
            3,
            "expected ',' or '>', found 'viewer'",
        ),
        (
            "namespace: t\n  owner<a>>\n",
            2,
            11,
            "expected ':', a relation, 'namespace:', 'theory:' or the end, found '>'",
        ),
        (
            "namespace: t\n  owner<a#>\n",
            2,
            9,
            "'a#' is not a valid name",
        ),
        (
            "namespace: t\n  owner<a#this>: this\n",
            2,
            9,
            "'this' is reserved",
        ),
    ] {
        let error = only(text)?;
        assert_eq!(error.relation.as_deref(), Some("owner"), "{text:?}");
        assert_eq!(error.place, place(line, column), "{text:?}: {error}");
        assert!(
            error.kind.to_string().ends_with(message),
            "{text:?}: {error}"
        );
    }
    Ok(())
}

#[test]
fn a_bad_constraint_doesnt_read_a_later_one_as_a_relation() -> TestResult {
    for text in [
        "namespace: group\n  member<@identity>\n  editor<!, group#member>: this\n",
        "namespace: t\n  editor<!>: a\n  a<@identity>\n",
        "namespace: t\n  editor<a b c d>: this\n",
    ] {
        let errors = refused(text)?;
        assert_eq!(errors.len(), 1, "{text:?}: {errors:?}");
        let first = errors.first().ok_or("no error")?;
        assert_eq!(first.relation.as_deref(), Some("editor"), "{text:?}");
    }
    let errors = refused("namespace: t\n  editor<!\n  viewer<!>\n")?;
    let relations: Vec<_> = errors.iter().map(|e| e.relation.as_deref()).collect();
    assert_eq!(relations, [Some("editor"), Some("viewer")]);
    Ok(())
}

#[test]
fn a_relation_whose_rewrite_fails_is_still_declared() -> TestResult {
    let error = only("namespace: t\n  a<@identity>: this (\n  b: a\n")?;
    assert_eq!(error.relation.as_deref(), Some("a"));
    let error = only("namespace: t\n  a: (\n  b: a\n")?;
    assert_eq!(error.relation.as_deref(), Some("a"));
    Ok(())
}

#[test]
fn every_problem_is_reported_in_document_order_once() -> TestResult {
    let text = "namespace: t
  a<@identity>: this |
  b<@identity>
  c<@identity>: this )
  d: undeclared
  e<@identity>: (this
  f<@identity>
";
    let errors = refused(text)?;
    let places: Vec<_> = errors
        .iter()
        .map(|error| {
            (
                error.relation.as_deref(),
                error.place.map(|place| place.line),
            )
        })
        .collect();
    assert_eq!(
        places,
        [
            (Some("a"), Some(3)),
            (Some("c"), Some(4)),
            (Some("d"), Some(5)),
            (Some("e"), Some(7)),
        ],
        "{errors:?}"
    );
    let first = messages(text)?;
    for _ in 0..10 {
        assert_eq!(messages(text)?, first);
    }
    Ok(())
}

fn messages(text: &str) -> TestResult<Vec<String>> {
    Ok(refused(text)?.iter().map(ToString::to_string).collect())
}

fn capped(text: &str, cap: usize) -> TestResult<Vec<TdlError>> {
    let settings = Settings {
        errors: cap,
        ..Settings::default()
    };
    let refusal = tdl::parse_with(text, settings)
        .err()
        .ok_or("a refused document")?;
    Ok(refusal.0)
}

#[test]
fn an_error_cap_of_any_size_is_held() -> TestResult {
    let text = format!("namespace: t\n{}", undeclared(3));
    assert_eq!(capped(&text, usize::MAX)?.len(), 3);
    Ok(())
}

#[test]
fn a_header_isnt_read_inside_a_malformed_name() -> TestResult {
    for text in [
        "x-namespace: t\nnamespace: t\n",
        "x.theory: 9-\nnamespace: t\n",
    ] {
        let error = only(text)?;
        assert_eq!(error.place, place(1, 1), "{text:?}");
        assert_eq!(error.namespace, None, "{text:?}");
    }
    Ok(())
}

#[test]
fn a_relation_isnt_read_inside_a_malformed_name() -> TestResult {
    let error = only("namespace: t\n  .rel<@identity>\n  rel<@identity>\n")?;
    assert_eq!(error.place, place(2, 3));
    Ok(())
}

fn undeclared(count: usize) -> String {
    (0..count)
        .map(|i| format!("  r{i}: undeclared\n"))
        .collect()
}

fn too_many(error: &TdlError, cap: usize) -> bool {
    matches!(error.kind, ErrorKind::TooManyErrors(at) if at == cap) && error.place.is_none()
}

#[test]
fn errors_stop_at_the_cap() -> TestResult {
    assert_eq!(Settings::default().errors, DEFAULT_MAX_ERRORS);
    assert_eq!(DEFAULT_MAX_ERRORS, 50);
    let errors = refused(&format!("namespace: t\n{}", undeclared(55)))?;
    assert_eq!(errors.len(), DEFAULT_MAX_ERRORS + 1);
    let [.., before, last] = errors.as_slice() else {
        return Err("too few errors".into());
    };
    assert!(too_many(last, DEFAULT_MAX_ERRORS));
    assert_eq!(before.relation.as_deref(), Some("r49"));
    assert_eq!(
        last.to_string(),
        "too many errors; the first 50 are reported"
    );
    let errors = capped("namespace: t\n  a: x\n  b: y\n", 1)?;
    let [first, second] = errors.as_slice() else {
        return Err(format!("expected two errors, got {errors:?}").into());
    };
    assert_eq!(first.relation.as_deref(), Some("a"));
    assert!(too_many(second, 1), "{errors:?}");
    for cap in [1, 3, 7] {
        let errors = capped(&format!("namespace: t\n{}", undeclared(cap)), cap)?;
        assert_eq!(errors.len(), cap);
        assert!(
            errors
                .iter()
                .all(|error| !matches!(error.kind, ErrorKind::TooManyErrors(_)))
        );
    }
    let text = format!(
        "namespace: a\n{}namespace: b\n  r: undeclared\n",
        undeclared(3)
    );
    let errors = capped(&text, 3)?;
    assert_eq!(errors.len(), 4);
    assert!(too_many(errors.last().ok_or("no error")?, 3));
    let many: String = (0..10 * DEFAULT_MAX_ERRORS)
        .map(|i| format!("namespace: n{i}\n  r: undeclared\n"))
        .collect();
    assert_eq!(refused(&many)?.len(), DEFAULT_MAX_ERRORS + 1);
    Ok(())
}

#[test]
fn errors_past_the_cap_keep_the_earliest_in_document_order() -> TestResult {
    let text = format!("namespace: t\n{}", "  a<\n".repeat(1000));
    for cap in [1, 2, 5, 50] {
        let errors = capped(&text, cap)?;
        assert_eq!(errors.len(), cap + 1, "{cap}");
        assert!(too_many(errors.last().ok_or("no error")?, cap));
        for (at, error) in errors.iter().take(cap).enumerate() {
            assert_eq!(error.place, place(3 + at / 2, 3), "{cap}: {error}");
            if at % 2 == 0 {
                assert!(matches!(error.kind, ErrorKind::Syntax { .. }), "{error}");
            } else {
                assert!(matches!(error.kind, ErrorKind::Namespace(_)), "{error}");
            }
        }
    }
    Ok(())
}

#[test]
fn a_comment_full_of_refused_characters_stops_at_the_cap() -> TestResult {
    let text = format!("//{}", "\u{1}".repeat(LARGE));
    let errors = refused(&text)?;
    assert_eq!(errors.len(), DEFAULT_MAX_ERRORS + 1);
    for (at, error) in errors.iter().take(DEFAULT_MAX_ERRORS).enumerate() {
        assert_eq!(error.place, place(1, 3 + at), "{error}");
    }
    let last = errors.last().ok_or("no error")?;
    assert!(too_many(last, DEFAULT_MAX_ERRORS), "{last}");
    Ok(())
}

#[test]
fn errors_in_comments_are_in_document_order_with_the_others() -> TestResult {
    let text = "namespace: t // \u{1}\n  r: é // \u{1}\u{1}\n  s: é\n";
    let places = [
        place(1, 17),
        place(2, 6),
        place(2, 11),
        place(2, 12),
        place(3, 6),
    ];
    for cap in 1..=places.len() {
        let errors = capped(text, cap)?;
        let found: Vec<_> = errors.iter().map(|error| error.place).collect();
        let mut expected = places[..].to_vec();
        expected.truncate(cap);
        if cap < places.len() {
            expected.push(None);
        }
        assert_eq!(found, expected, "{cap}");
    }
    Ok(())
}

#[test]
fn errors_name_their_place_and_namespace() -> TestResult {
    let error = only("namespace: t\n  // é\n  r: é")?;
    assert_eq!(
        error.to_string(),
        "line 3, column 6: namespace 't', relation 'r': \
         expected 'this', a relation name or '(', found 'é'"
    );
    let error = only("theory: io\nnamespace: t\n  r<@identity>\n  r<@identity>")?;
    assert_eq!(
        error.to_string(),
        "line 4, column 3: namespace 'io.t': relation 'r' is declared more than once"
    );
    let error = only("theory: t\nnamespace: a\nnamespace: a")?;
    assert_eq!(error.namespace.as_deref(), Some("t.a"));
    assert_eq!(
        error.to_string(),
        "line 3, column 1: namespace 't.a' is declared twice"
    );
    let error = only("theory: t\nnamespace: 1a")?;
    assert_eq!(
        error.to_string(),
        "line 2, column 12: 't.1a' is not a valid name"
    );
    for (text, shown) in [
        (
            "namespace: t\n  a-b<@identity>\n",
            "line 2, column 3: namespace 't': 'a-b' is not a valid name",
        ),
        (
            "namespace: t\n  r<a-b>\n",
            "line 2, column 5: namespace 't', relation 'r': 'a-b' is not a valid name",
        ),
        (
            "namespace: t\n  a: b\n  b: a\n",
            "line 2, column 3: namespace 't': rewrite cycle: a -> b -> a",
        ),
    ] {
        assert_eq!(only(text)?.to_string(), shown, "{text:?}");
    }
    Ok(())
}

#[test]
fn columns_count_characters_on_their_line() -> TestResult {
    let error = only("namespace: t\n  a<@identity> // ü ü\n  r<@identity>: this | ü")?;
    assert_eq!(error.place, place(3, 24));
    let error = only("namespace: t\n  é<@identity>")?;
    assert_eq!(error.place, place(2, 3));
    let error = only("namespace: t\n  r<é, ü>")?;
    assert_eq!(error.place, place(2, 5));
    let error = only("namespace: t\n  r<@identity>: this\n    | this\n    ! ü")?;
    assert_eq!(error.place, place(4, 7));
    let error = only("namespace: t\n  r: 😀 | a")?;
    assert_eq!(error.place, place(2, 6));
    let error = only("namespace: t\n  a<@identity>\n  r: ((a) | a")?;
    assert_eq!(error.place, place(3, 14));
    let error = only("namespace: t\n  r: // note")?;
    assert_eq!(error.place, place(2, 13));
    Ok(())
}

#[test]
fn an_error_quotes_a_bounded_and_escaped_cut() -> TestResult {
    let long = "n".repeat(1000);
    let error = only(&format!("namespace: t\n  {long}<@identity>"))?;
    let quoted = format!("{}...", "n".repeat(MAX_QUOTE_BYTES - 3));
    assert_eq!(error.relation.as_deref(), Some(quoted.as_str()));
    assert!(matches!(&error.kind, ErrorKind::Name(NameError::TooLong(name, _)) if *name == quoted));
    let wide = "€".repeat(30);
    let error = only(&format!("namespace: {wide}"))?;
    let ErrorKind::Name(NameError::Invalid(name)) = &error.kind else {
        return Err(format!("expected an invalid name, got {error}").into());
    };
    assert_eq!(*name, format!("{}...", "€".repeat(20)));
    let error = only(&format!("namespace: {long}"))?;
    assert!(error.to_string().len() < 300, "{error}");
    let error = only(&format!("namespace: t\n  r<{long}#a>"))?;
    assert!(error.to_string().len() < 300, "{error}");
    Ok(())
}

const ERROR_BYTES: usize = 6 * MAX_QUOTE_BYTES;

#[test]
fn a_huge_failed_theory_name_is_quoted_cut_in_every_name_under_it() -> TestResult {
    let theory = format!("{}.x", "t".repeat(100_000));
    let constraints: Vec<_> = (0..1000).map(|i| format!("n{i}, n{i}")).collect();
    let errors = refused(&format!(
        "theory: {theory}\nnamespace: a\n  r<{}>\n",
        constraints.join(", ")
    ))?;
    assert!(errors.len() > DEFAULT_MAX_ERRORS / 2);
    let cut = format!("{}...", "t".repeat(MAX_QUOTE_BYTES - 3));
    for error in &errors {
        assert!(error.to_string().len() < ERROR_BYTES, "{error}");
    }
    let duplicate = errors.get(1).ok_or("a duplicate constraint")?;
    assert_eq!(duplicate.namespace.as_deref(), Some(cut.as_str()));
    assert_eq!(
        duplicate.kind.to_string(),
        format!("relation 'r' declares constraint '{cut}' more than once")
    );
    Ok(())
}

#[test]
fn a_huge_malformed_relation_name_is_quoted_cut_in_every_problem() -> TestResult {
    let relation = format!("r-{}", "r".repeat(100_000));
    let targets: Vec<_> = (0..1000).map(|i| format!("x{i}")).collect();
    let errors = refused(&format!(
        "namespace: a\n  {relation}: {}\n",
        targets.join(" | ")
    ))?;
    assert_eq!(errors.len(), DEFAULT_MAX_ERRORS + 1);
    for error in &errors {
        assert!(error.to_string().len() < ERROR_BYTES, "{error}");
    }
    Ok(())
}

#[test]
fn an_error_escapes_hidden_characters() -> TestResult {
    for code in [
        0x07, 0x1b, 0x7f, 0x9b, 0x200b, 0x202e, 0xfeff, 0x2066, 0xa0, 0x1680, 0x2000, 0x2003,
        0x200a, 0x202f, 0x205f, 0x3000, 0x2800, 0x3164, 0x115f, 0x13430, 0x13441, 0x13442, 0x16fe4,
        0x1d159,
    ] {
        let c = char::from_u32(code).ok_or("a character")?;
        for text in [
            format!("namespace: t\n  r<@identity>: a{c}b"),
            format!("namespace: t\n  a: a | {c}"),
            format!("namespace: t{c}"),
            format!("namespace: t\n  a<{c}>"),
        ] {
            let error = refused(&text)?.into_iter().next().ok_or("no error")?;
            let message = error.to_string();
            assert!(!message.contains(c), "{code:x}: {message}");
            assert!(
                message.contains(&format!("u{{{code:04x}}}")),
                "{code:x}: {message}"
            );
        }
    }
    for plain in ["a b", " !\"#$%&'()*+,-./0123456789:;<=>?", "@[\\]^_`{|}~"] {
        assert_eq!(sungma_lang::name::quote(plain), plain);
    }
    Ok(())
}

#[test]
fn a_refusal_joins_its_errors() -> TestResult {
    let refusal: Refusal = tdl::parse("namespace: t\n  a: x\n  b: y\n")
        .err()
        .ok_or("parsed")?;
    assert_eq!(
        refusal.joined("; "),
        "line 2, column 3: namespace 't': relation 'a' references 'x', which the namespace doesn't declare; \
         line 3, column 3: namespace 't': relation 'b' references 'y', which the namespace doesn't declare"
    );
    Ok(())
}

#[test]
fn a_refused_document_shows_one_error_per_line() -> TestResult {
    let refusal = tdl::parse("namespace: t\n  a: x\n  b: y\n")
        .err()
        .ok_or("parsed")?;
    assert_eq!(
        refusal.to_string(),
        "line 2, column 3: namespace 't': relation 'a' references 'x', \
         which the namespace doesn't declare\n\
         line 3, column 3: namespace 't': relation 'b' references 'y', \
         which the namespace doesn't declare"
    );
    Ok(())
}

#[test]
fn parse_one_takes_a_document_of_one_namespace() -> TestResult {
    let document = tdl::parse_one("theory: t\nnamespace: a\n")?;
    assert_eq!(document.namespace.as_str(), "t.a");
    let Problems(errors) = tdl::parse_one("namespace: a\nnamespace: b\n")
        .err()
        .ok_or("two namespaces")?;
    let [error] = errors.as_slice() else {
        return Err(format!("expected one error, got {errors:?}").into());
    };
    assert_eq!(
        error.to_string(),
        "a document here declares one namespace, not 2"
    );
    let Problems(errors) = tdl::parse_one("namespace: a\n  r: x\n")
        .err()
        .ok_or("a refused namespace")?;
    let first = errors.first().ok_or("no error")?;
    assert!(matches!(first.kind, ErrorKind::Namespace(_)));
    Ok(())
}

#[test]
fn a_constraint_reads_as_written_outside_a_theory() {
    assert_eq!(tdl::constraint("@identity"), Ok(Constraint::Identity));
    assert_eq!(
        tdl::constraint("drive.folder"),
        Ok(Constraint::Resource(namespace_name("drive.folder")))
    );
    assert_eq!(
        tdl::constraint("group#member"),
        Ok(Constraint::Subjectset(
            namespace_name("group"),
            relation("member")
        ))
    );
    assert_eq!(
        tdl::constraint("identity"),
        Ok(Constraint::Resource(namespace_name("identity")))
    );
    for text in ["a b", "a#this", "@identity#a", "@other", ""] {
        assert!(tdl::constraint(text).is_err(), "{text:?}");
    }
}

#[test]
fn a_document_has_no_size_limit() -> TestResult {
    let text = format!("{}namespace: t", " ".repeat(2 * LARGE));
    assert_eq!(tdl::parse_one(&text)?.namespace.as_str(), "t");
    Ok(())
}

#[test]
fn names_hold_at_their_limits() -> TestResult {
    let name = "n".repeat(MAX_NAMESPACE_BYTES - 2);
    one(&format!("theory: t\nnamespace: {name}"))?;
    let error = only(&format!("theory: tt\nnamespace: {name}"))?;
    assert!(
        matches!(error.kind, ErrorKind::Name(NameError::TooLong(..))),
        "{error}"
    );
    let dotted = format!("a.{}", "n".repeat(MAX_NAMESPACE_BYTES - 2));
    assert_eq!(
        one(&format!("namespace: {dotted}"))?.namespace.as_str(),
        dotted
    );
    let error = only(&format!("namespace: {dotted}n"))?;
    assert!(
        matches!(error.kind, ErrorKind::Name(NameError::TooLong(..))),
        "{error}"
    );
    let rest = format!("b.{}", "n".repeat(MAX_NAMESPACE_BYTES - 4));
    assert_eq!(
        one(&format!("theory: a\nnamespace: {rest}"))?
            .namespace
            .as_str()
            .len(),
        MAX_NAMESPACE_BYTES
    );
    let error = only(&format!("theory: a\nnamespace: {rest}n"))?;
    assert!(
        matches!(error.kind, ErrorKind::Name(NameError::TooLong(..))),
        "{error}"
    );
    let error = only(&format!("theory: a\nnamespace: b\n  r<{rest}n>\n"))?;
    assert!(
        matches!(error.kind, ErrorKind::Name(NameError::TooLong(..))),
        "{error}"
    );
    one(&format!("theory: a\nnamespace: b\n  r<..{dotted}>\n"))?;
    let name = "n".repeat(MAX_RELATION_BYTES);
    one(&format!("namespace: t\n  {name}<@identity>"))?;
    let error = only(&format!("namespace: t\n  {name}n<@identity>"))?;
    assert!(
        matches!(error.kind, ErrorKind::Name(NameError::TooLong(..))),
        "{error}"
    );
    Ok(())
}

fn chain(levels: usize) -> String {
    format!("this{}", " ! this".repeat(levels - 1))
}

fn grouped(groups: usize) -> String {
    format!("{}this{}", "(".repeat(groups), ")".repeat(groups))
}

fn depth_case(rewrite: &str) -> String {
    format!("namespace: t\n  r<@identity>: {rewrite}")
}

fn with_stack(bytes: usize, test: impl FnOnce() -> TestResult + Send + 'static) -> TestResult {
    std::thread::Builder::new()
        .stack_size(bytes)
        .spawn(test)?
        .join()
        .map_err(|_| "the test panicked")?
}

fn depth_of(levels: usize) -> TestResult<RewriteDepth> {
    RewriteDepth::new(levels).ok_or_else(|| format!("{levels} is past the upper limit").into())
}

#[test]
fn the_deepest_setting_fits_a_small_stack() -> TestResult {
    with_stack(2 * 1024 * 1024, || {
        let settings = Settings {
            depth: RewriteDepth::MAX,
            ..Settings::default()
        };
        assert!(tdl::parse_with(&depth_case(&grouped(200_000)), settings).is_err());
        tdl::parse_with(&depth_case(&grouped(DEEPEST)), settings)?;
        tdl::parse_with(&right_grouped(DEEPEST), settings)?;
        let union = (1..DEEPEST).fold(This, |rewrite, _| Union(nonempty![rewrite]));
        let namespace = Namespace::with_depth(
            vec![(relation("r"), union, vec![Constraint::Identity])],
            RewriteDepth::MAX,
        )?;
        let mapped: Named = namespace.map(Clone::clone, Clone::clone)?;
        assert_eq!(
            mapped.rewrite(&relation("r")),
            namespace.rewrite(&relation("r"))
        );
        assert_eq!(namespace.names(), [&relation("r")]);
        assert!(!format!("{namespace:?}").is_empty());
        Ok(())
    })
}

#[test]
fn the_depth_limit_holds_for_levels_and_for_parentheses() -> TestResult {
    const AT: usize = "  r<@identity>: ".len();
    for settings in [
        Settings::default(),
        Settings {
            depth: depth_of(7)?,
            ..Settings::default()
        },
        Settings {
            depth: depth_of(DEEPEST / 2)?,
            ..Settings::default()
        },
    ] {
        let depth = settings.depth.levels();
        let parse = |text: &str| tdl::parse_with(text, settings);
        parse(&depth_case(&chain(depth)))?;
        let Problems(errors) = parse(&depth_case(&chain(depth + 1)))
            .err()
            .ok_or("past the limit")?;
        let [error] = errors.as_slice() else {
            return Err(format!("expected one error, got {errors:?}").into());
        };
        assert!(
            matches!(
                error.kind,
                ErrorKind::Namespace(NamespaceError::TooDeep(limit)) if limit == depth
            ),
            "{error}"
        );
        assert_eq!(error.place, place(2, AT + 5 + 7 * (depth - 1) + 1));
        parse(&depth_case(&grouped(depth)))?;
        let Problems(errors) = parse(&depth_case(&grouped(depth + 1)))
            .err()
            .ok_or("past the limit")?;
        let [error] = errors.as_slice() else {
            return Err(format!("expected one error, got {errors:?}").into());
        };
        assert!(
            matches!(error.kind, ErrorKind::TooManyParentheses(limit) if limit == depth),
            "{error}"
        );
        assert_eq!(error.place, place(2, AT + depth + 1));
    }
    assert_eq!(Settings::default().depth.levels(), DEEPEST);
    let groups = vec!["(this)"; DEEPEST + 1].join(" | ");
    one(&depth_case(&groups))?;
    let wide = vec!["this"; 10 * DEEPEST].join(" | ");
    one(&depth_case(&wide))?;
    Ok(())
}

#[test]
fn the_depth_limit_counts_every_kind_of_level() -> TestResult {
    let nested = |levels: usize| {
        let mut rewrite = "this".to_owned();
        for level in 1..levels {
            let operator = if level % 2 == 0 { "|" } else { "&" };
            rewrite = format!("this {operator} ({rewrite})");
        }
        rewrite
    };
    one(&depth_case(&nested(DEEPEST)))?;
    let error = only(&depth_case(&nested(DEEPEST + 1)))?;
    assert!(
        matches!(error.kind, ErrorKind::Namespace(NamespaceError::TooDeep(_))),
        "{error}"
    );
    assert_eq!(error.place, place(2, "  r<@identity>: this |".len()));
    let shallow = Settings {
        depth: depth_of(DEEPEST - 10)?,
        ..Settings::default()
    };
    let past_shallow = depth_case(&nested(DEEPEST - 8));
    assert!(tdl::parse_with(&past_shallow, shallow).is_err());
    one(&past_shallow)?;
    Ok(())
}

#[test]
fn there_is_no_cap_on_relations_or_rewrite_length() -> TestResult {
    let relations: String = (0..2000).map(|i| format!("  r{i}<@identity>\n")).collect();
    let document = one(&format!("namespace: t\n{relations}"))?;
    assert_eq!(document.relations.relations().count(), 2000);
    let long = vec!["this"; 5000].join(" | ");
    one(&depth_case(&long))?;
    Ok(())
}

#[test]
fn the_printer_writes_the_canonical_form() -> TestResult {
    let documents = parsed(DRIVE)?;
    let mut reversed = parsed(DRIVE)?;
    reversed.reverse();
    let expected = "theory: drive

namespace: file
  auditor<@identity>: this & viewer
  banned<@identity>
  editor<..group#member, @identity>: this | owner
  owner<@identity>
  parent<@identity, folder, folder#owner>
  viewer<..group#member, @identity>: (this | editor | (parent, viewer)) ! banned
namespace: folder
  banned<..group#member, @identity>
  owner<@identity>
  parent<folder>
  viewer<..group#member, @identity>: (this | (parent, viewer)) ! banned
";
    assert_eq!(print(&documents), expected);
    assert_eq!(print(&reversed), expected);
    assert_eq!(print(&parsed("namespace: user")?), "namespace: user\n");
    Ok(())
}

#[test]
fn every_fixture_is_in_canonical_form() -> TestResult {
    for text in FIXTURES {
        assert_eq!(print(&parsed(text)?), *text);
    }
    Ok(())
}

#[test]
fn undotted_namespaces_print_first_then_each_theory() -> TestResult {
    let documents = parsed(
        "namespace: b
namespace: a
theory: y
namespace: a
theory: x
namespace: b
         namespace: c.d
namespace: e.f
namespace: x.g
theory: c
namespace: d
",
    )?;
    assert_eq!(
        names(&documents),
        ["b", "a", "y.a", "x.b", "x.c.d", "x.e.f", "x.x.g", "c.d"]
    );
    let expected = "namespace: a
namespace: b

theory: c

namespace: d

theory: x

namespace: b
namespace: c.d
namespace: e.f
namespace: x.g

theory: y

namespace: a
";
    let printed = print(&documents);
    assert_eq!(printed, expected);
    let again = parsed(&printed)?;
    assert!(same(&documents, &again), "{printed}");
    assert_eq!(
        print(&parsed("theory: x\nnamespace: a\nnamespace: b\n")?),
        "theory: x\n\nnamespace: a\nnamespace: b\n"
    );
    assert_eq!(
        print(&parsed("namespace: b\nnamespace: a\n")?),
        "namespace: a\nnamespace: b\n"
    );
    Ok(())
}

#[test]
fn a_constraint_outside_its_namespaces_theory_prints_with_dots() -> TestResult {
    let documents = parsed(
        "namespace: file
  owner<@identity, drive.folder#owner>
theory: drive
namespace: folder
  owner<@identity, ..file#owner, ..io.pipe, folder, ..sungma.group#member, x.y#r>
namespace: x.y
  r<..drive, ..drive.folder>
",
    )?;
    let [_, folder, nested] = documents.as_slice() else {
        return Err("expected three namespaces".into());
    };
    assert_eq!(
        constraints_of(folder, "owner"),
        [
            "@identity",
            "drive.folder",
            "drive.x.y#r",
            "file#owner",
            "io.pipe",
            "sungma.group#member",
        ]
    );
    assert_eq!(constraints_of(nested, "r"), ["drive", "drive.folder"]);
    let expected = "namespace: file
  owner<@identity, drive.folder#owner>

theory: drive

namespace: folder
  owner<..file#owner, ..io.pipe, ..sungma.group#member, @identity, folder, x.y#r>
namespace: x.y
  r<..drive, folder>
";
    let printed = print(&documents);
    assert_eq!(printed, expected);
    let again = parsed(&printed)?;
    assert!(same(&documents, &again), "{printed}");
    assert_eq!(print(&again), printed);
    Ok(())
}

#[test]
fn constraints_print_sorted_with_the_prefix_taken_off() -> TestResult {
    let documents = parsed(
        "theory: t\nnamespace: a\n  r<..t.t.b, @identity, c#s, ..t.identity, ..u.v.w>: this | s\n  s<@identity>\n",
    )?;
    assert_eq!(
        constraints_of(documents.first().ok_or("no namespace")?, "r"),
        ["@identity", "t.c#s", "t.identity", "t.t.b", "u.v.w"]
    );
    let printed = print(&documents);
    assert_eq!(
        printed,
        "theory: t\n\nnamespace: a\n  r<..u.v.w, @identity, c#s, identity, t.b>: this | s\n  s<@identity>\n"
    );
    let again = parsed(&printed)?;
    assert!(same(&documents, &again));
    let documents = parsed("namespace: a\n  r<b, ..x.y, b#r>\n")?;
    assert_eq!(print(&documents), "namespace: a\n  r<b, b#r, x.y>\n");
    Ok(())
}

fn built(
    namespace: &str,
    relations: Vec<(&str, Rewrite<&str>, Vec<NamedConstraint>)>,
) -> TestResult<NamespaceDocument> {
    let relations = relations
        .into_iter()
        .map(|(name, rewrite, constraints)| {
            (
                relation(name),
                rewrite.map(&mut |name| relation(name)),
                constraints,
            )
        })
        .collect();
    Ok(NamespaceDocument {
        namespace: namespace_name(namespace),
        relations: Namespace::new(relations)?,
    })
}

#[test]
fn the_printer_prints_what_no_document_declares() -> TestResult {
    assert_eq!(print(&[]), "");
    let once = "namespace: a\n  r<@identity>\n";
    let mut twice = parsed(once)?;
    twice.extend(parsed(once)?);
    assert_eq!(print(&twice), format!("{once}{once}"));
    let identities = || vec![Constraint::Identity];
    for (rewrite, line) in [
        (Union(nonempty![This]), "  r<@identity>"),
        (Intersection(nonempty![This]), "  r<@identity>"),
        (
            Union(nonempty![Intersection(nonempty![exclusion(
                This,
                Computed("s")
            )])]),
            "  r<@identity>: this ! s",
        ),
        (
            exclusion(This, Union(nonempty![Computed("s")])),
            "  r<@identity>: this ! s",
        ),
        (
            exclusion(
                Union(nonempty![This, Computed("s")]),
                Union(nonempty![Computed("s")]),
            ),
            "  r<@identity>: (this | s) ! s",
        ),
        (
            exclusion(
                This,
                Intersection(nonempty![Union(nonempty![Computed("s"), Computed("s")])]),
            ),
            "  r<@identity>: this ! (s | s)",
        ),
        (
            Union(nonempty![
                Union(nonempty![Union(nonempty![Computed("s"), This])]),
                Computed("s"),
            ]),
            "  r<@identity>: (s | this) | s",
        ),
    ] {
        let document = built(
            "t",
            vec![("r", rewrite, identities()), ("s", This, identities())],
        )?;
        let printed = print(&[document]);
        assert_eq!(printed.lines().nth(1), Some(line), "{printed}");
    }
    for namespace in ["1t", "a b", "a:b", ""] {
        let bad = built(namespace, vec![])?;
        assert_eq!(print(&[bad]), format!("namespace: {namespace}\n"));
    }
    assert_eq!(
        print(&[built("a..b", vec![])?]),
        "theory: a\n\nnamespace: .b\n"
    );
    let bad = built(
        "t",
        vec![
            (
                "this",
                exclusion(
                    This,
                    Union(nonempty![
                        Computed("THIS"),
                        FactTo {
                            factset: "theory",
                            computed: "a b",
                        },
                    ]),
                ),
                vec![
                    Constraint::Resource(namespace_name("a b")),
                    Constraint::Subjectset(namespace_name("t"), relation("a:b")),
                    Constraint::Subjectset(namespace_name("a.1"), relation("this")),
                ],
            ),
            ("THIS", This, identities()),
            ("theory", This, identities()),
        ],
    )?;
    assert_eq!(
        print(&[bad]),
        "namespace: t
  THIS<@identity>
  theory<@identity>
  this<a b, a.1#this, t#a:b>: this ! (THIS | (theory, a b))
"
    );
    Ok(())
}

#[test]
fn the_printer_prints_references_it_doesnt_check() -> TestResult {
    let subjectset = |namespace: &str, name: &str| {
        Constraint::Subjectset(namespace_name(namespace), relation(name))
    };
    let b = || built("b", vec![("m", This, vec![Constraint::Identity])]);
    let a = built("a", vec![("r", This, vec![subjectset("b", "x")])])?;
    assert_eq!(
        print(&[a, b()?]),
        "namespace: a\n  r<b#x>\nnamespace: b\n  m<@identity>\n"
    );
    let s = built("s", vec![("r", This, vec![subjectset("s", "x")])])?;
    assert_eq!(print(&[s]), "namespace: s\n  r<s#x>\n");
    let a = built(
        "a",
        vec![
            (
                "p",
                This,
                vec![
                    Constraint::Resource(namespace_name("a")),
                    Constraint::Resource(namespace_name("b")),
                ],
            ),
            (
                "v",
                FactTo {
                    factset: "p",
                    computed: "x",
                },
                vec![],
            ),
        ],
    )?;
    assert_eq!(
        print(&[a, b()?]),
        "namespace: a\n  p<a, b>\n  v: (p, x)\nnamespace: b\n  m<@identity>\n"
    );
    let a = built(
        "a",
        vec![
            (
                "r",
                This,
                vec![
                    subjectset("b", "x"),
                    subjectset("elsewhere", "x"),
                    subjectset("a", "p"),
                ],
            ),
            (
                "p",
                This,
                vec![
                    Constraint::Resource(namespace_name("elsewhere")),
                    Constraint::Resource(namespace_name("b")),
                ],
            ),
            (
                "v",
                FactTo {
                    factset: "p",
                    computed: "x",
                },
                vec![],
            ),
        ],
    )?;
    let documents = [a, b()?];
    let printed = print(&documents);
    assert!(same(&parsed(&printed)?, &documents));
    Ok(())
}

#[test]
fn the_printer_prints_a_rewrite_past_the_depth_limit() -> TestResult {
    let at_limit = parsed(&depth_case(&chain(DEEPEST)))?;
    let printed = print(&at_limit);
    assert!(same(&parsed(&printed)?, &at_limit));
    let mut right = This;
    for _ in 1..DEEPEST {
        right = exclusion(This, right);
    }
    let documents = vec![NamespaceDocument {
        namespace: namespace_name("t"),
        relations: Namespace::new(vec![(relation("r"), right, vec![Constraint::Identity])])?,
    }];
    let printed = print(&documents);
    assert_eq!(printed, right_grouped(DEEPEST));
    assert!(same(&parsed(&printed)?, &documents));
    let shallow = Settings {
        depth: depth_of(DEEPEST / 2)?,
        ..Settings::default()
    };
    assert!(tdl::parse_with(&printed, shallow).is_err());
    assert!(tdl::parse_with(&print(&at_limit), shallow).is_err());
    Ok(())
}

fn right_grouped(levels: usize) -> String {
    let groups = levels - 2;
    format!(
        "namespace: t\n  r<@identity>: {}this ! this{}\n",
        "this ! (".repeat(groups),
        ")".repeat(groups)
    )
}

const NAMES: [&str; 4] = ["r0", "r1", "r2", "r3"];

fn leaf(at: usize) -> BoxedStrategy<Rewrite<RelationName>> {
    let any_name = || proptest::sample::select(NAMES.to_vec());
    let fact_to = (any_name(), any_name()).prop_map(|(f, c)| fact_to(f, c));
    if at + 1 == NAMES.len() {
        prop_oneof![Just(This), fact_to].boxed()
    } else {
        let later = NAMES.iter().skip(at + 1).copied().collect::<Vec<_>>();
        let later = proptest::sample::select(later).prop_map(name);
        prop_oneof![Just(This), fact_to, later].boxed()
    }
}

fn small(at: usize) -> BoxedStrategy<Rewrite<RelationName>> {
    leaf(at)
        .prop_recursive(4, 24, 3, |inner| {
            prop_oneof![
                (inner.clone(), vec(inner.clone(), 1..3))
                    .prop_map(|(first, rest)| union(first, rest)),
                (inner.clone(), vec(inner.clone(), 1..3))
                    .prop_map(|(first, rest)| intersection(first, rest)),
                (inner.clone(), inner).prop_map(|(base, excluded)| exclusion(base, excluded)),
            ]
        })
        .boxed()
}

fn deep(at: usize) -> BoxedStrategy<Rewrite<RelationName>> {
    let levels = prop_oneof![Just(DEEPEST - 1), 0..DEEPEST];
    (leaf(at), levels)
        .prop_flat_map(move |(first, levels)| {
            vec((0..5u8, leaf(at)), levels).prop_map(move |spine| {
                spine
                    .into_iter()
                    .fold(first.clone(), |inner, (kind, beside)| match kind {
                        0 => Union(nonempty![inner, beside]),
                        1 => Intersection(nonempty![inner, beside]),
                        2 => exclusion(inner, beside),
                        3 => Union(nonempty![beside, inner]),
                        _ => exclusion(beside, inner),
                    })
            })
        })
        .boxed()
}

fn wide(at: usize) -> BoxedStrategy<Rewrite<RelationName>> {
    (any::<bool>(), leaf(at), vec(leaf(at), 1..299))
        .prop_map(|(union, first, rest)| {
            if union {
                self::union(first, rest)
            } else {
                intersection(first, rest)
            }
        })
        .boxed()
}

fn tree(at: usize) -> BoxedStrategy<Rewrite<RelationName>> {
    prop_oneof![small(at), deep(at), wide(at)].boxed()
}

const CONSTRAINT_KINDS: [&str; 10] = [
    "@identity",
    "folder",
    "drive.file",
    "drive.x.file",
    "..io.folder",
    "drive.group#member",
    "group#member",
    "t.group#member",
    "SELF#r1",
    "SELF#r3",
];

type Constraints = Result<Vec<NamedConstraint>, NameError>;

fn constraints(own: &'static str) -> impl Strategy<Value = Constraints> {
    proptest::sample::subsequence(CONSTRAINT_KINDS.to_vec(), 1..5)
        .prop_shuffle()
        .prop_map(move |kinds| {
            kinds
                .into_iter()
                .map(|kind| tdl::constraint(&kind.replace("SELF", own)))
                .collect()
        })
}

type Generated = Vec<(RelationName, Rewrite<RelationName>, Constraints)>;

fn relations(own: &'static str) -> impl Strategy<Value = Generated> {
    let declared = move |at| {
        (tree(at), constraints(own)).prop_map(|(tree, constraints)| {
            let constraints = if tree.reads_this() {
                constraints
            } else {
                Ok(vec![])
            };
            (tree, constraints)
        })
    };
    (declared(0), declared(1), declared(2), declared(3)).prop_map(|(a, b, c, d)| {
        NAMES
            .iter()
            .map(|name| relation(name))
            .zip([a, b, c, d])
            .map(|(name, (tree, constraints))| (name, tree, constraints))
            .collect()
    })
}

fn theories() -> impl Strategy<Value = Vec<&'static str>> {
    let pool =
        |names: &[&'static str]| proptest::sample::subsequence(names.to_vec(), 1..=names.len());
    prop_oneof![
        pool(&["t", "u"]),
        pool(&["drive.t", "drive.u", "drive.x.y"]),
        pool(&["t", "drive.t", "drive.x.y", "io.t", "io.u", "sungma.root"]),
    ]
}

fn namespaces() -> impl Strategy<Value = Vec<(&'static str, Generated)>> {
    theories().prop_flat_map(|names| {
        names
            .into_iter()
            .map(|own| relations(own).prop_map(move |relations| (own, relations)))
            .collect::<Vec<_>>()
    })
}

const TOKENS: [&str; 12] = [
    "this", "r0", "r1", "r2", "(", ")", ",", "|", "&", "!", " ", "\n",
];

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn printed_namespaces_parse_back_equal(namespaces in namespaces()) {
        let mut documents = Vec::new();
        for (name, generated) in namespaces {
            let mut relations = Vec::new();
            for (relation, tree, constraints) in generated {
                relations.push((relation, tree, constraints?));
            }
            documents.push(NamespaceDocument {
                namespace: namespace_name(name),
                relations: Namespace::new(relations)?,
            });
        }
        let text = print(&documents);
        let again = tdl::parse(&text)
            .map_err(|errors| TestCaseError::fail(format!("{text}\n{errors:?}")))?
            .namespaces;
        prop_assert!(same(&documents, &again), "{}", text);
        prop_assert_eq!(print(&again), text);
    }
}

proptest! {
    #[test]
    fn rewrite_text_parses_prints_and_parses_alike(
        tokens in vec(proptest::sample::select(TOKENS.to_vec()), 1..40),
    ) {
        let expression = tokens.concat();
        let text = format!(
            "namespace: t\n  r0<@identity>\n  r1<@identity>\n  r2<@identity>\n{}{expression}",
            signature(&expression)
        );
        if let Ok(tdl::Parsed { namespaces: documents, .. }) = tdl::parse(&text) {
            let printed = print(&documents);
            let again = parsed(&printed).map_err(fail)?;
            prop_assert!(same(&again, &documents));
            prop_assert_eq!(print(&again), printed);
        }
    }

    #[test]
    fn any_text_is_parsed_or_refused(text in any::<String>()) {
        let _ = tdl::parse(&text);
    }

    #[test]
    fn any_near_tdl_text_is_parsed_or_refused(
        text in r"(theory|namespace|this|@identity|\.\.|//|[:<>.,()|&!/ \t\r\n#rt0-9\u{2028}\u{202e}])*",
    ) {
        if let Ok(tdl::Parsed { namespaces: documents, .. }) = tdl::parse(&text) {
            let printed = print(&documents);
            let again = parsed(&printed).map_err(fail)?;
            prop_assert!(same(&again, &documents));
            prop_assert_eq!(print(&again), printed);
        }
    }
}

const LINEAR_TIME_BOUND: Duration = Duration::from_secs(60);

#[test]
fn the_longest_chain_of_computed_subjectsets_is_accepted() -> TestResult {
    let mut relations = String::from("namespace: t\n");
    let mut count = 0;
    loop {
        let line = format!("  r{count}: r{}\n", count + 1);
        if relations.len() + line.len() + 32 > LARGE {
            break;
        }
        relations.push_str(&line);
        count += 1;
    }
    relations.push_str(&format!("  r{count}<@identity>\n"));
    assert!(relations.len() <= LARGE);
    assert!(count >= 100_000, "{count} computed subjectsets");
    let start = Instant::now();
    let document = one(&relations)?;
    assert!(start.elapsed() < LINEAR_TIME_BOUND);
    assert_eq!(document.relations.relations().count(), count + 1);
    Ok(())
}

#[test]
fn the_largest_set_of_relations_reaching_each_other_is_one_cycle() -> TestResult {
    let line =
        |i: usize, count: usize| format!("  r{i}: r{} | r{}\n", (i + 1) % count, (i + 7) % count);
    let mut count = 1000;
    loop {
        let size: usize = 13
            + (0..count + 1000)
                .map(|i| line(i, count + 1000).len())
                .sum::<usize>();
        if size > LARGE {
            break;
        }
        count += 1000;
    }
    let ring: String = (0..count).map(|i| line(i, count)).collect();
    let text = format!("namespace: t\n{ring}");
    assert!(text.len() <= LARGE);
    let start = Instant::now();
    let error = only(&text)?;
    assert!(start.elapsed() < LINEAR_TIME_BOUND);
    let ErrorKind::Namespace(NamespaceError::RewriteCycle { path, .. }) = error.kind else {
        return Err(format!("expected a cycle, got {error}").into());
    };
    assert_eq!(path.first(), path.last());
    assert_eq!(error.relation.as_deref(), Some("r0"));
    Ok(())
}

#[test]
fn a_long_chain_of_operators_is_refused_without_a_crash() -> TestResult {
    let chain = vec!["b"; 900_000].join("!");
    let text = format!("namespace: t\n  b<@identity>\n  a: {chain}");
    assert!(text.len() <= LARGE);
    let start = Instant::now();
    let error = only(&text)?;
    assert!(start.elapsed() < LINEAR_TIME_BOUND);
    assert!(
        matches!(error.kind, ErrorKind::Namespace(NamespaceError::TooDeep(_))),
        "{error}"
    );
    assert_eq!(error.place, place(3, 5 + 2 * DEEPEST));
    let groups = 1_000_000;
    let error = only(&format!(
        "namespace: t\n  a<@identity>: {}",
        grouped(groups)
    ))?;
    assert!(
        matches!(error.kind, ErrorKind::TooManyParentheses(_)),
        "{error}"
    );
    let opens = "(".repeat(LARGE - 100);
    let error = only(&format!("namespace: t\n  a<@identity>: {opens}"))?;
    assert!(
        matches!(error.kind, ErrorKind::TooManyParentheses(_)),
        "{error}"
    );
    Ok(())
}

#[test]
fn a_namespace_built_far_larger_than_a_document_is_checked_without_a_crash() -> TestResult {
    let count = 300_000;
    let mut relations: Vec<_> = (0..count)
        .map(|i| {
            (
                relation(&format!("r{i}")),
                name(&format!("r{}", i + 1)),
                vec![],
            )
        })
        .collect();
    relations.push((
        relation(&format!("r{count}")),
        This,
        vec![Constraint::Identity],
    ));
    let start = Instant::now();
    let chain = Namespace::new(relations)?;
    let document = NamespaceDocument {
        namespace: namespace_name("t"),
        relations: chain,
    };
    let printed = print(&[document]);
    assert!(printed.len() > LARGE);
    let ring: Vec<_> = (0..count)
        .map(|i| {
            (
                relation(&format!("r{i}")),
                name(&format!("r{}", (i + 1) % count)),
                vec![],
            )
        })
        .collect::<Vec<(RelationName, Rewrite<RelationName>, Vec<NamedConstraint>)>>();
    let Problems(problems) = Namespace::new(ring).err().ok_or("a ring is a cycle")?;
    assert_eq!(problems.len(), 1);
    assert!(start.elapsed() < LINEAR_TIME_BOUND);
    Ok(())
}

#[test]
fn a_failed_check_doesnt_hide_the_references_to_its_own_namespace() -> TestResult {
    assert_eq!(
        messages(
            "namespace: folder
  parent<folder>
  owner<folder#nope>
  viewer: (parent, gone)
  x: missing
"
        )?,
        [
            "line 3, column 3: namespace 'folder': relation 'owner' has constraint 'folder#nope', whose namespace doesn't declare its relation".to_owned(),
            "line 4, column 3: relation 'viewer': a factset allows namespace 'folder', which doesn't declare computed subjectset 'gone'".to_owned(),
            "line 5, column 3: namespace 'folder': relation 'x' references 'missing', which the namespace doesn't declare".to_owned(),
        ]
    );
    Ok(())
}

#[test]
fn a_reference_repeated_by_a_duplicate_is_reported_once() -> TestResult {
    for text in [
        "namespace: t\n  r<t#x, t#x>\n",
        "namespace: t\n  r<t#x>\n  r<t#x>\n",
        "namespace: t\n  p<t>\n  r: (p, x)\n  r: (p, x)\n",
    ] {
        let found = messages(text)?;
        assert_eq!(found.len(), 2, "{text:?}: {found:?}");
    }
    let found = messages("namespace: t\n  p<t>\n  p<b>\n  r: (p, x)\n")?;
    assert_eq!(found.len(), 2, "{found:?}");
    let found = messages("namespace: t\n  p<b>\n  p<t>\n  r: (p, x)\n")?;
    assert_eq!(found.len(), 1, "{found:?}");
    Ok(())
}

#[test]
fn a_failed_relation_causes_no_further_reference_errors() -> TestResult {
    for text in [
        "namespace: t\n  p<t, !>\n  p2<!>\n  x<@identity>\n  r: (p, x) | (p2, x)\n",
        "namespace: t\n  p<t>\n  x: (\n  r: (p, x)\n",
    ] {
        let errors = refused(text)?;
        assert!(
            errors
                .iter()
                .all(|error| matches!(error.kind, ErrorKind::Syntax { .. })),
            "{text:?}: {errors:?}"
        );
    }
    Ok(())
}

#[test]
fn a_name_followed_by_a_colon_or_bracket_inside_a_list_is_one_error() -> TestResult {
    for (text, column, message) in [
        (
            "namespace: f\n  o<@identity, group:member>\n",
            21,
            "expected ',' or '>', found ':'",
        ),
        (
            "namespace: f\n  o<group#member:x>\n",
            17,
            "expected ',' or '>', found ':'",
        ),
        (
            "namespace: f\n  o<@identity,\n    group:member>\n",
            10,
            "expected ',' or '>', found ':'",
        ),
        (
            "namespace: f\n  o<a viewer: b>\n",
            7,
            "expected ',' or '>', found 'viewer'",
        ),
        (
            "namespace: f\n  o<!, group:member>: this\n",
            5,
            "expected a constraint, found '!'",
        ),
    ] {
        let error = only(text)?;
        assert_eq!(error.relation.as_deref(), Some("o"), "{text:?}");
        assert_eq!(error.place.map(|at| at.column), Some(column), "{text:?}");
        assert_eq!(error.kind.to_string(), message, "{text:?}");
    }
    Ok(())
}

#[test]
fn a_list_left_open_doesnt_swallow_the_next_relation() -> TestResult {
    for text in [
        "namespace: t\n  o<a\n  v<@identity>\n  r: v\n",
        "namespace: t\n  o<a v<@identity>\n  r: v\n",
        "namespace: t\n  o<a, v: w\n  w<@identity>\n  r: v\n",
        "namespace: t\n  o<a\n  v: w\n  w<@identity>\n  r: v\n",
        "namespace: t\n  o<a\n  v: v2\n  v2<@identity>\nnamespace: u\n  r<b>\n",
        "namespace: t\n  o<a\nnamespace: u\n  r<b>\n",
    ] {
        let error = only(text)?;
        assert_eq!(error.relation.as_deref(), Some("o"), "{text:?}");
    }
    Ok(())
}

#[test]
fn a_theory_without_a_name_gives_its_namespaces_no_full_name() -> TestResult {
    for text in [
        "theory:\nnamespace: a\ntheory:\nnamespace: a\n",
        "theory: 9\nnamespace: a\ntheory: 9\nnamespace: a\n",
        "namespace: a\ntheory:\nnamespace: a\n",
    ] {
        let errors = refused(text)?;
        assert!(
            errors
                .iter()
                .all(|error| !matches!(error.kind, ErrorKind::DuplicateNamespace(_))),
            "{text:?}: {errors:?}"
        );
    }
    let errors = refused("theory:\nnamespace: a\nnamespace: a\n")?;
    assert!(
        errors
            .iter()
            .any(|error| matches!(error.kind, ErrorKind::DuplicateNamespace(_))),
        "{errors:?}"
    );
    let found = messages("theory:\nnamespace: a\n  r<a#x>\n  s: y\n")?;
    assert_eq!(
        found,
        [
            "line 2, column 1: expected a theory name, found 'namespace'",
            "line 3, column 3: relation 'r' has constraint 'a#x', whose namespace doesn't declare its relation",
            "line 4, column 3: relation 's' references 'y', which the namespace doesn't declare",
        ]
    );
    let errors = refused("theory:\nnamespace: 1a\n")?;
    assert!(
        errors.iter().all(|error| error.namespace.is_none()),
        "{errors:?}"
    );
    Ok(())
}

#[test]
fn a_namespace_without_a_name_isnt_named_in_its_errors() -> TestResult {
    for text in [
        "namespace:\n  r: x\n",
        "theory: t\nnamespace:\n  r: x\n",
        "namespace:\n  r<@identity>: this |\n",
    ] {
        let errors = refused(text)?;
        assert_eq!(errors.len(), 2, "{text:?}: {errors:?}");
        for error in errors {
            assert_eq!(error.namespace, None, "{text:?}: {error}");
            assert!(!error.to_string().contains("namespace ''"), "{error}");
        }
    }
    Ok(())
}

#[test]
fn a_rewrite_cut_short_names_what_cut_it() -> TestResult {
    for (text, found) in [
        (
            "namespace: t\n  r<@identity>: this |\n  b<@identity>\n",
            "'b'",
        ),
        (
            "namespace: t\n  r<@identity>: this !\nnamespace: u\n",
            "'namespace'",
        ),
        ("namespace: t\n  b<@identity>\n  r: (b,\n  c: b\n", "'c'"),
        ("namespace: t\n  r<@identity>: this |\n", "the end"),
    ] {
        let error = only(text)?;
        assert!(
            error.kind.to_string().ends_with(&format!("found {found}")),
            "{text:?}: {error}"
        );
    }
    Ok(())
}

#[test]
fn a_list_left_open_ends_at_a_header() -> TestResult {
    let errors = refused("namespace: t\n  o<a\nnamespace: u\n  >\n")?;
    let namespaces: Vec<_> = errors.iter().map(|e| e.namespace.as_deref()).collect();
    assert_eq!(namespaces, [Some("t"), Some("u")], "{errors:?}");
    Ok(())
}

#[test]
fn a_long_relation_name_with_many_undeclared_references_is_refused_in_linear_time() -> TestResult {
    let name = "r".repeat(LARGE / 2);
    let constraints: Vec<_> = (0..100_000).map(|i| format!("n#r{i}")).collect();
    let fact_tos: Vec<_> = (0..100_000).map(|i| format!("(f, r{i})")).collect();
    for text in [
        format!("namespace: n\n  {name}<{}>\n", constraints.join(", ")),
        format!("namespace: n\n  f<n>\n  {name}: {}\n", fact_tos.join(" | ")),
    ] {
        let start = Instant::now();
        refused(&text)?;
        assert!(start.elapsed() < LINEAR_TIME_BOUND);
    }
    Ok(())
}

#[test]
fn dots_under_a_theory_without_a_name_dont_name_an_unprefixed_namespace() -> TestResult {
    for text in [
        "theory:\nnamespace: a\n  r<..a#x>\n",
        "theory:\nnamespace: a\n  p<..a>\n  v: (p, y)\n",
        "theory:\nnamespace: a\n  r<a, ..a>\n",
    ] {
        let error = only(text)?;
        assert_eq!(error.place, place(2, 1), "{text:?}: {error}");
    }
    assert_eq!(
        messages("theory:\nnamespace: a\n  r<a#x>\n")?
            .last()
            .map(String::as_str),
        Some(
            "line 3, column 3: relation 'r' has constraint 'a#x', whose namespace doesn't declare its relation"
        )
    );
    assert_eq!(
        messages("theory:\nnamespace: a\n  r<..a, ..a>\n")?
            .last()
            .map(String::as_str),
        Some("line 3, column 3: relation 'r' declares constraint '..a' more than once")
    );
    Ok(())
}
