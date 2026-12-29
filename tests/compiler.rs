use proptest::{collection::vec, prelude::*};
use sungma_lang::{
    compiler::{bytes, compile},
    non_empty::NonEmpty,
    nonempty,
    rewrite::Rewrite::{self, Computed, Exclusion, FactTo, Intersection, This, Union},
};

const PARENT: u32 = 3;
const VIEWER: u32 = 4;
const EDITOR: u32 = 5;
const BANNED: u32 = 9;

type TestResult = Result<(), Box<dyn std::error::Error + Send + Sync>>;

fn exclusion(base: Rewrite<u32>, excluded: Rewrite<u32>) -> Rewrite<u32> {
    Exclusion(Box::new(base), Box::new(excluded))
}

fn assert_compiles(rewrite: Rewrite<u32>, words: &[u32]) -> TestResult {
    assert_eq!(compile(&rewrite)?, words);
    assert_eq!(decode(words), Some(rewrite));
    Ok(())
}

fn hex(words: &[u32]) -> String {
    let bytes = bytes(words);
    let words: Vec<String> = bytes
        .chunks(4)
        .map(|word| word.iter().map(|byte| format!("{byte:02x}")).collect())
        .collect();
    words.join(" ")
}

fn read(words: &mut impl Iterator<Item = u32>) -> Option<Rewrite<u32>> {
    Some(match words.next()? {
        1 => This,
        2 => Computed(words.next()?),
        3 => FactTo {
            factset: words.next()?,
            computed: words.next()?,
        },
        4 => Union(operands(words)?),
        5 => Intersection(operands(words)?),
        6 => exclusion(read(words)?, read(words)?),
        _ => return None,
    })
}

fn operands(words: &mut impl Iterator<Item = u32>) -> Option<NonEmpty<Rewrite<u32>>> {
    let count = words.next()?;
    NonEmpty::new((0..count).map(|_| read(words)).collect::<Option<_>>()?)
}

fn decode(words: &[u32]) -> Option<Rewrite<u32>> {
    let mut words = words.iter().copied();
    let rewrite = read(&mut words)?;
    words.next().is_none().then_some(rewrite)
}

#[test]
fn every_example_of_the_bytecode_document_compiles_to_its_words_and_bytes() -> TestResult {
    let examples: [(Rewrite<u32>, &[u32], &str); 4] = [
        (This, &[1], "00000001"),
        (
            Union(nonempty![This, Computed(EDITOR)]),
            &[4, 2, 1, 2, 5],
            "00000004 00000002 00000001 00000002 00000005",
        ),
        (
            exclusion(Union(nonempty![This, Computed(EDITOR)]), Computed(BANNED)),
            &[6, 4, 2, 1, 2, 5, 2, 9],
            "00000006 00000004 00000002 00000001 00000002 00000005 00000002 00000009",
        ),
        (
            Union(nonempty![
                This,
                FactTo {
                    factset: PARENT,
                    computed: VIEWER
                }
            ]),
            &[4, 2, 1, 3, 3, 4],
            "00000004 00000002 00000001 00000003 00000003 00000004",
        ),
    ];
    for (rewrite, words, layout) in examples {
        assert_compiles(rewrite, words)?;
        assert_eq!(hex(words), layout);
    }
    Ok(())
}

#[test]
fn nested_unions_stay_nested() -> TestResult {
    assert_compiles(
        Union(nonempty![
            Computed(EDITOR),
            Union(nonempty![Computed(BANNED), Computed(VIEWER)])
        ]),
        &[4, 2, 2, 5, 4, 2, 2, 9, 2, 4],
    )?;
    assert_compiles(
        Union(nonempty![
            Union(nonempty![Computed(EDITOR), Computed(BANNED)]),
            Computed(VIEWER)
        ]),
        &[4, 2, 4, 2, 2, 5, 2, 9, 2, 4],
    )?;
    assert_compiles(
        Union(nonempty![
            Computed(EDITOR),
            Computed(BANNED),
            Computed(VIEWER)
        ]),
        &[4, 3, 2, 5, 2, 9, 2, 4],
    )
}

#[test]
fn the_base_of_an_exclusion_comes_first() -> TestResult {
    assert_compiles(
        exclusion(Computed(EDITOR), Computed(BANNED)),
        &[6, 2, 5, 2, 9],
    )?;
    assert_compiles(
        exclusion(Computed(BANNED), Computed(EDITOR)),
        &[6, 2, 9, 2, 5],
    )
}

#[test]
fn nested_exclusions_stay_nested() -> TestResult {
    assert_compiles(
        exclusion(
            exclusion(Computed(EDITOR), Computed(BANNED)),
            Computed(VIEWER),
        ),
        &[6, 6, 2, 5, 2, 9, 2, 4],
    )?;
    assert_compiles(
        exclusion(
            Computed(EDITOR),
            exclusion(Computed(BANNED), Computed(VIEWER)),
        ),
        &[6, 2, 5, 6, 2, 9, 2, 4],
    )
}

#[test]
fn a_union_or_intersection_of_one_keeps_its_operator() -> TestResult {
    assert_compiles(Union(nonempty![Computed(EDITOR)]), &[4, 1, 2, 5])?;
    assert_compiles(Intersection(nonempty![Computed(EDITOR)]), &[5, 1, 2, 5])
}

#[test]
fn an_id_may_be_an_opcode() -> TestResult {
    assert_compiles(Computed(VIEWER), &[2, 4])
}

#[test]
fn the_first_and_last_ids_are_ids_like_any_other() -> TestResult {
    assert_compiles(Computed(0), &[2, 0])?;
    assert_compiles(Computed(u32::MAX), &[2, u32::MAX])?;
    assert_compiles(
        FactTo {
            factset: u32::MAX,
            computed: 0,
        },
        &[3, u32::MAX, 0],
    )?;
    assert_eq!(bytes(&[0, u32::MAX]), [0, 0, 0, 0, 255, 255, 255, 255]);
    assert_eq!(bytes(&[16_909_060]), [1, 2, 3, 4]);
    Ok(())
}

#[test]
fn the_same_operand_twice_is_kept_twice() -> TestResult {
    assert_compiles(
        Union(nonempty![Computed(EDITOR), Computed(EDITOR)]),
        &[4, 2, 2, 5, 2, 5],
    )
}

#[test]
fn two_names_with_one_id_compile_as_one() -> TestResult {
    assert_compiles(
        exclusion(Computed(EDITOR), Computed(EDITOR)),
        &[6, 2, 5, 2, 5],
    )
}

#[test]
fn an_intersection_has_its_own_opcode() -> TestResult {
    assert_compiles(
        Intersection(nonempty![Computed(EDITOR), Computed(VIEWER)]),
        &[5, 2, 2, 5, 2, 4],
    )
}

#[test]
fn the_test_decoder_refuses_what_is_not_well_formed() {
    let lists: [&[u32]; 5] = [&[], &[7], &[4, 0], &[4, 3, 1, 2, 5], &[1, 2, 5]];
    for words in lists {
        assert_eq!(decode(words), None, "{words:?}");
    }
}

fn size(rewrite: &Rewrite<u32>) -> usize {
    1 + match rewrite {
        This | Computed(_) | FactTo { .. } => 0,
        Union(operands) | Intersection(operands) => operands.iter().map(size).sum(),
        Exclusion(base, excluded) => size(base) + size(excluded),
    }
}

fn leaf() -> impl Strategy<Value = Rewrite<u32>> + Clone {
    prop_oneof![
        Just(This),
        any::<u32>().prop_map(Computed),
        any::<(u32, u32)>().prop_map(|(factset, computed)| FactTo { factset, computed }),
    ]
}

fn operator(
    operand: impl Strategy<Value = Rewrite<u32>> + Clone,
    widest: usize,
) -> impl Strategy<Value = Rewrite<u32>> {
    let operands = vec(operand.clone(), 1..=widest).prop_filter_map("an operand", NonEmpty::new);
    prop_oneof![
        operands.clone().prop_map(Union),
        operands.prop_map(Intersection),
        (operand.clone(), operand).prop_map(|(base, excluded)| exclusion(base, excluded)),
    ]
}

fn bushy() -> impl Strategy<Value = Rewrite<u32>> {
    leaf().prop_recursive(6, 64, 5, |operand| operator(operand, 5))
}

fn wide() -> impl Strategy<Value = Rewrite<u32>> {
    operator(leaf(), 300)
}

fn deep() -> impl Strategy<Value = Rewrite<u32>> {
    (leaf(), vec((0..4u8, leaf()), 0..200)).prop_map(|(innermost, levels)| {
        levels
            .into_iter()
            .fold(innermost, |inner, (shape, other)| match shape {
                0 => Union(nonempty![inner]),
                1 => Intersection(nonempty![other, inner]),
                2 => exclusion(inner, other),
                _ => exclusion(other, inner),
            })
    })
}

proptest! {
    #[test]
    fn any_rewrite_compiles_and_reads_back(rewrite in prop_oneof![bushy(), wide(), deep()]) {
        let words = compile(&rewrite)?;
        prop_assert!(words.len() <= 3 * size(&rewrite));
        let layout = bytes(&words);
        prop_assert_eq!(layout.len(), 4 * words.len());
        let restored: Result<Vec<u32>, _> = layout
            .chunks(4)
            .map(|word| <[u8; 4]>::try_from(word).map(u32::from_be_bytes))
            .collect();
        prop_assert_eq!(&restored?, &words);
        prop_assert_eq!(decode(&words), Some(rewrite));
    }
}
