use std::slice;

use thiserror::Error;

use crate::{non_empty::NonEmpty, rewrite::Rewrite};

const THIS: u32 = 1;
const COMPUTED: u32 = 2;
const FACT_TO: u32 = 3;
const UNION: u32 = 4;
const INTERSECTION: u32 = 5;
const EXCLUSION: u32 = 6;

#[derive(Debug, Error, PartialEq, Eq)]
#[error("a union or intersection has more operands than a count can hold")]
pub struct TooManyOperands;

enum Item<'a> {
    Node(&'a Rewrite<u32>),
    Operands(slice::Iter<'a, Rewrite<u32>>),
}

pub fn compile(rewrite: &Rewrite<u32>) -> Result<Vec<u32>, TooManyOperands> {
    let mut stack = vec![Item::Node(rewrite)];
    let mut words = Vec::new();
    while let Some(item) = stack.pop() {
        match item {
            Item::Operands(mut operands) => {
                if let Some(operand) = operands.next() {
                    stack.extend([Item::Operands(operands), Item::Node(operand)]);
                }
            }
            Item::Node(Rewrite::This) => words.push(THIS),
            Item::Node(Rewrite::Computed(relation)) => words.extend([COMPUTED, *relation]),
            Item::Node(Rewrite::FactTo { factset, computed }) => {
                words.extend([FACT_TO, *factset, *computed]);
            }
            Item::Node(Rewrite::Union(operands)) => {
                open_operands(UNION, operands, &mut stack, &mut words)?;
            }
            Item::Node(Rewrite::Intersection(operands)) => {
                open_operands(INTERSECTION, operands, &mut stack, &mut words)?;
            }
            Item::Node(Rewrite::Exclusion(base, excluded)) => {
                words.push(EXCLUSION);
                stack.extend([Item::Node(excluded), Item::Node(base)]);
            }
        }
    }
    Ok(words)
}

fn open_operands<'a>(
    opcode: u32,
    operands: &'a NonEmpty<Rewrite<u32>>,
    stack: &mut Vec<Item<'a>>,
    words: &mut Vec<u32>,
) -> Result<(), TooManyOperands> {
    words.extend([opcode, count(operands.len())?]);
    let (first, rest) = operands.first_and_rest();
    stack.extend([Item::Operands(rest.iter()), Item::Node(first)]);
    Ok(())
}

pub fn bytes(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|word| word.to_be_bytes()).collect()
}

fn count(operands: usize) -> Result<u32, TooManyOperands> {
    u32::try_from(operands).map_err(|_| TooManyOperands)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_largest_count_is_the_largest_word() -> Result<(), Box<dyn std::error::Error>> {
        let most = usize::try_from(u32::MAX)?;
        assert_eq!(count(most), Ok(u32::MAX));
        let over = most.checked_add(1).ok_or("usize is too narrow")?;
        assert_eq!(count(over), Err(TooManyOperands));
        Ok(())
    }
}
