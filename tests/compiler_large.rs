use std::thread;

use sungma_lang::{
    compiler::compile,
    non_empty::NonEmpty,
    rewrite::Rewrite::{self, Computed, Exclusion, This, Union},
};

const EDITOR: u32 = 5;
const BANNED: u32 = 9;

const MILLION: u32 = 1_000_000;

const ORDINARY_STACK: usize = 2 * 1024 * 1024;

type TestResult = Result<(), Box<dyn std::error::Error + Send + Sync>>;

fn on_an_ordinary_stack(test: fn() -> TestResult) -> TestResult {
    let thread = thread::Builder::new()
        .stack_size(ORDINARY_STACK)
        .spawn(test)?;
    thread.join().map_err(|_| "the thread failed")?
}

fn nested(leaf: Rewrite<u32>, wrap: impl Fn(Rewrite<u32>) -> Rewrite<u32>) -> Rewrite<u32> {
    (0..MILLION).fold(leaf, |inner, _| wrap(inner))
}

fn repeated(words: &[u32]) -> impl Iterator<Item = u32> {
    (0..MILLION).flat_map(|_| words.iter().copied())
}

#[test]
fn an_exclusion_nested_a_million_deep_in_its_base_compiles() -> TestResult {
    on_an_ordinary_stack(|| {
        let rewrite = nested(Computed(EDITOR), |base| {
            Exclusion(Box::new(base), Box::new(Computed(BANNED)))
        });
        let expected: Vec<u32> = repeated(&[6])
            .chain([2, EDITOR])
            .chain(repeated(&[2, BANNED]))
            .collect();
        assert!(compile(&rewrite)? == expected);
        Ok(())
    })
}

#[test]
fn an_exclusion_nested_a_million_deep_in_its_excluded_side_compiles() -> TestResult {
    on_an_ordinary_stack(|| {
        let rewrite = nested(Computed(BANNED), |excluded| {
            Exclusion(Box::new(Computed(EDITOR)), Box::new(excluded))
        });
        let expected: Vec<u32> = repeated(&[6, 2, EDITOR]).chain([2, BANNED]).collect();
        assert!(compile(&rewrite)? == expected);
        Ok(())
    })
}

#[test]
fn a_union_nested_a_million_deep_compiles() -> TestResult {
    on_an_ordinary_stack(|| {
        let rewrite = nested(This, |operand| Union(NonEmpty::one(operand)));
        let expected: Vec<u32> = repeated(&[4, 1]).chain([1]).collect();
        assert!(compile(&rewrite)? == expected);
        Ok(())
    })
}

#[test]
fn a_union_of_a_million_operands_compiles() -> TestResult {
    on_an_ordinary_stack(|| {
        let operands = (0..MILLION).map(Computed).collect();
        let rewrite = Union(NonEmpty::new(operands).ok_or("no operands")?);
        let expected: Vec<u32> = [4, MILLION]
            .into_iter()
            .chain((0..MILLION).flat_map(|id| [2, id]))
            .collect();
        assert!(compile(&rewrite)? == expected);
        Ok(())
    })
}
