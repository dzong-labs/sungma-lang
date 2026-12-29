use std::{convert::Infallible, fmt::Write};

use crate::{
    name::{NamespaceName, RelationName},
    rewrite::Rewrite,
};

use super::{Named, NamedConstraint, OUTSIDE};

pub fn print(namespaces: &[(&NamespaceName, &Named)]) -> String {
    let mut sorted: Vec<_> = namespaces
        .iter()
        .map(|&(name, relations)| {
            let (theory, written) = match name.as_str().split_once('.') {
                Some((theory, rest)) => (Some(theory), rest),
                None => (None, name.as_str()),
            };
            (theory, name, written, relations)
        })
        .collect();
    sorted.sort_by(|(one, a, ..), (other, b, ..)| (one, a).cmp(&(other, b)));
    let mut text = String::new();
    let mut section = None;
    for (theory, _, written, relations) in sorted {
        if let Some(theory) = theory
            && section != Some(theory)
        {
            if !text.is_empty() {
                text.push('\n');
            }
            let _ = writeln!(text, "theory: {theory}\n");
            section = Some(theory);
        }
        let _ = writeln!(text, "namespace: {written}");
        write_relations(&mut text, theory, relations);
    }
    text
}

fn write_relations(text: &mut String, theory: Option<&str>, relations: &Named) {
    let mut sorted: Vec<_> = relations.relations().collect();
    sorted.sort_by_key(|(relation, _)| *relation);
    for (relation, rewrite) in sorted {
        let mut constraints: Vec<_> = relations
            .constraints(relation)
            .iter()
            .map(|constraint| written_constraint(constraint, theory))
            .collect();
        constraints.sort();
        let _ = write!(text, "  {relation}");
        if !constraints.is_empty() {
            let _ = write!(text, "<{}>", constraints.join(", "));
        }
        if constraints.is_empty() || !matches!(as_printed(rewrite), Rewrite::This) {
            text.push_str(": ");
            expression(text, rewrite);
        }
        text.push('\n');
    }
}

fn written_constraint(constraint: &NamedConstraint, theory: Option<&str>) -> String {
    let Ok(written) = constraint.try_map(
        &mut |name: &NamespaceName| {
            let name = name.as_str();
            Ok::<_, Infallible>(match theory {
                None => name.to_owned(),
                Some(theory) => match name
                    .strip_prefix(theory)
                    .and_then(|rest| rest.strip_prefix('.'))
                {
                    Some(rest) => rest.to_owned(),
                    None => format!("{OUTSIDE}{name}"),
                },
            })
        },
        &mut |relation: &RelationName| Ok(relation.clone()),
    );
    written.to_string()
}

enum Step<'r> {
    Node(&'r Rewrite<RelationName>, bool),
    Text(&'static str),
}

fn expression(text: &mut String, rewrite: &Rewrite<RelationName>) {
    let mut steps = vec![Step::Node(as_printed(rewrite), false)];
    while let Some(step) = steps.pop() {
        let (rewrite, parenthesize) = match step {
            Step::Text(written) => {
                text.push_str(written);
                continue;
            }
            Step::Node(rewrite, parenthesize) => (rewrite, parenthesize),
        };
        if parenthesize {
            text.push('(');
            steps.push(Step::Text(")"));
        }
        match rewrite {
            Rewrite::This => text.push_str("this"),
            Rewrite::Computed(relation) => text.push_str(relation.as_str()),
            Rewrite::FactTo { factset, computed } => {
                let _ = write!(text, "({factset}, {computed})");
            }
            Rewrite::Union(operands) => {
                push_operands(&mut steps, operands.iter(), " | ", |operand| {
                    matches!(operand, Rewrite::Union(_))
                });
            }
            Rewrite::Intersection(operands) => {
                push_operands(&mut steps, operands.iter(), " & ", |operand| {
                    matches!(operand, Rewrite::Union(_) | Rewrite::Intersection(_))
                });
            }
            Rewrite::Exclusion(base, excluded) => {
                let excluded = as_printed(excluded);
                steps.push(Step::Node(
                    excluded,
                    matches!(
                        excluded,
                        Rewrite::Union(_) | Rewrite::Intersection(_) | Rewrite::Exclusion(..)
                    ),
                ));
                steps.push(Step::Text(" ! "));
                let base = as_printed(base);
                steps.push(Step::Node(
                    base,
                    matches!(base, Rewrite::Union(_) | Rewrite::Intersection(_)),
                ));
            }
        }
    }
}

fn push_operands<'r>(
    steps: &mut Vec<Step<'r>>,
    operands: impl DoubleEndedIterator<Item = &'r Rewrite<RelationName>>,
    symbol: &'static str,
    needs_parentheses: fn(&Rewrite<RelationName>) -> bool,
) {
    for (i, operand) in operands.rev().enumerate() {
        if i > 0 {
            steps.push(Step::Text(symbol));
        }
        let operand = as_printed(operand);
        steps.push(Step::Node(operand, needs_parentheses(operand)));
    }
}

fn as_printed(mut rewrite: &Rewrite<RelationName>) -> &Rewrite<RelationName> {
    while let Rewrite::Union(operands) | Rewrite::Intersection(operands) = rewrite
        && let [operand] = &operands[..]
    {
        rewrite = operand;
    }
    rewrite
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_rewrite_a_million_deep_prints_without_a_crash() {
        const LEVELS: usize = 1_000_000;
        let mut rewrite = Rewrite::This;
        for _ in 1..LEVELS {
            rewrite = Rewrite::Exclusion(Box::new(Rewrite::This), Box::new(rewrite));
        }
        let mut printed = String::new();
        expression(&mut printed, &rewrite);
        let groups = LEVELS - 2;
        let expected = format!(
            "{}this ! this{}",
            "this ! (".repeat(groups),
            ")".repeat(groups)
        );
        assert!(printed == expected, "printed {} bytes", printed.len());
    }
}
