use proptest::prelude::*;
use sungma_lang::name::{
    MAX_NAMESPACE_BYTES, MAX_QUOTE_BYTES, MAX_RELATION_BYTES, NameError, NamespaceName,
    RelationName, quote,
};

type TestResult<T = ()> = Result<T, Box<dyn std::error::Error + Send + Sync>>;

const NAMESPACE: &str = "[a-zA-Z_][a-zA-Z0-9_]{0,20}(\\.[a-zA-Z_][a-zA-Z0-9_]{0,20}){0,1}";
const RELATION: &str = "[a-zA-Z_][a-zA-Z0-9_]{0,40}";

#[test]
fn names_follow_the_grammar() {
    for text in ["", "fi le", "file.", ".file", "a..b", "a.1b", "a:b", "a#b"] {
        assert_eq!(
            text.parse::<NamespaceName>(),
            Err(NameError::Invalid(text.to_owned()))
        );
    }
    for text in ["", "view er", "1a", "a.b", "a:b", "a#b"] {
        assert_eq!(
            text.parse::<RelationName>(),
            Err(NameError::Invalid(text.to_owned()))
        );
    }
}

#[test]
fn a_name_is_at_most_its_limit() {
    let name = |len: usize| "n".repeat(len);
    assert!(name(MAX_NAMESPACE_BYTES).parse::<NamespaceName>().is_ok());
    let long = name(MAX_NAMESPACE_BYTES + 1);
    assert_eq!(
        long.parse::<NamespaceName>(),
        Err(NameError::TooLong(quote(&long), MAX_NAMESPACE_BYTES))
    );
    assert!(name(MAX_RELATION_BYTES).parse::<RelationName>().is_ok());
    let long = name(MAX_RELATION_BYTES + 1);
    assert_eq!(
        long.parse::<RelationName>(),
        Err(NameError::TooLong(quote(&long), MAX_RELATION_BYTES))
    );
}

#[test]
fn a_name_has_checked_and_unchecked_constructors() {
    assert_eq!(
        NamespaceName::try_from("drive.file").map(|name| name.to_string()),
        Ok("drive.file".to_owned())
    );
    assert_eq!(
        RelationName::try_from("this"),
        Err(NameError::Reserved("this".to_owned()))
    );
    assert_eq!(RelationName::new_unchecked("this").as_ref(), "this");
    assert!(NamespaceName::new_unchecked("a b") < NamespaceName::new_unchecked("b"));
}

#[test]
fn namespace_and_theory_are_reserved_relation_names_in_any_casing() {
    for reserved in [
        "namespace",
        "Namespace",
        "NAMESPACE",
        "theory",
        "Theory",
        "THEORY",
    ] {
        assert_eq!(
            RelationName::try_from(reserved),
            Err(NameError::Reserved(reserved.to_owned()))
        );
        assert!(NamespaceName::try_from(reserved).is_ok());
    }
    for reserved in ["this", "This"] {
        assert_eq!(
            RelationName::try_from(reserved),
            Err(NameError::Reserved(reserved.to_owned()))
        );
    }
    assert!(RelationName::try_from("namespaces").is_ok());
    assert!(RelationName::try_from("theory_").is_ok());
}

#[test]
fn this_is_reserved_as_a_namespace_segment_in_any_casing() {
    for reserved in ["this", "This", "THIS", "a.this", "tHiS.a", "a.b.This"] {
        assert_eq!(
            NamespaceName::try_from(reserved),
            Err(NameError::Reserved(reserved.to_owned()))
        );
    }
    for allowed in ["thisone", "a.this_", "_this", "these.a"] {
        assert!(NamespaceName::try_from(allowed).is_ok(), "{allowed}");
    }
    assert_eq!(NamespaceName::new_unchecked("this").as_ref(), "this");
}

fn reserved_segment(namespace: &str) -> bool {
    namespace
        .split('.')
        .any(|segment| segment.eq_ignore_ascii_case("this"))
}

#[test]
fn a_name_error_quotes_a_bounded_and_escaped_cut_of_the_text() -> TestResult {
    let long = format!("{}{}", "x".repeat(300), '\u{202e}');
    let error = long.parse::<NamespaceName>().err().ok_or("parsed")?;
    assert_eq!(
        error,
        NameError::TooLong(format!("{}...", "x".repeat(61)), MAX_NAMESPACE_BYTES)
    );
    let hidden = format!("a{}b", '\u{202e}');
    let error = hidden
        .parse::<NamespaceName>()
        .err()
        .ok_or("parsed")?
        .to_string();
    assert!(error.contains("a\\u{202e}b"), "{error}");
    Ok(())
}

proptest! {
    #[test]
    fn a_name_of_the_grammar_prints_as_written(namespace in NAMESPACE, relation in RELATION) {
        prop_assume!(!reserved_segment(&namespace));
        prop_assume!(
            !["this", "namespace", "theory"]
                .iter()
                .any(|reserved| relation.eq_ignore_ascii_case(reserved))
        );
        prop_assert_eq!(namespace.parse::<NamespaceName>()?.to_string(), namespace);
        prop_assert_eq!(relation.parse::<RelationName>()?.to_string(), relation);
    }
}

#[test]
fn a_quote_counts_its_escapes_toward_its_bound() -> TestResult {
    let hidden = '\u{200b}'.to_string().repeat(20);
    let NameError::Invalid(quoted) = hidden.parse::<NamespaceName>().err().ok_or("parsed")? else {
        return Err("expected an invalid name".into());
    };
    assert_eq!(quoted, format!("{}...", "\\u{200b}".repeat(7)));
    for code in [0x1bca0, 0x1d173] {
        let c = char::from_u32(code).ok_or("not a char")?;
        let error = format!("a{c}")
            .parse::<NamespaceName>()
            .err()
            .ok_or("parsed")?
            .to_string();
        assert!(!error.contains(c), "{code:x}: {error}");
    }
    Ok(())
}

#[test]
fn a_cut_quote_fits_its_bound_with_the_cut_mark() {
    let text = |len: usize| "x".repeat(len);
    assert_eq!(quote(&text(MAX_QUOTE_BYTES)), text(MAX_QUOTE_BYTES));
    let cut = quote(&text(MAX_QUOTE_BYTES + 1));
    assert_eq!(cut, format!("{}...", text(MAX_QUOTE_BYTES - 3)));
    assert_eq!(cut.len(), MAX_QUOTE_BYTES);
}

#[test]
fn a_quote_escapes_right_to_left_characters() {
    for c in [
        '\u{05d0}',
        '\u{0627}',
        '\u{0661}',
        '\u{066b}',
        '\u{10900}',
        '\u{1e900}',
        '\u{0590}',
        '\u{08ff}',
        '\u{fb1d}',
        '\u{fdff}',
        '\u{fe70}',
        '\u{feff}',
        '\u{10800}',
        '\u{10fff}',
        '\u{1e800}',
        '\u{1efff}',
    ] {
        assert_eq!(
            quote(&c.to_string()),
            format!("\\u{{{:04x}}}", u32::from(c))
        );
    }
}

#[test]
fn a_quote_shows_left_to_right_characters() {
    for text in [
        "Größe ÄÖÜäöüß",
        "Жёлудь",
        "\u{058f}\u{0903}\u{fb17}\u{ff01}\u{10000}\u{11003}\u{1e7fe}\u{1f000}",
    ] {
        assert_eq!(quote(text), text);
    }
}
