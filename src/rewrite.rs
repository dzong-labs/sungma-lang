use std::{convert::Infallible, mem};

use crate::non_empty::NonEmpty;

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Rewrite<R> {
    This,
    Computed(R),
    FactTo { factset: R, computed: R },
    Union(NonEmpty<Rewrite<R>>),
    Intersection(NonEmpty<Rewrite<R>>),
    Exclusion(Box<Rewrite<R>>, Box<Rewrite<R>>),
}

impl<R> Rewrite<R> {
    pub fn map<S>(&self, f: &mut impl FnMut(&R) -> S) -> Rewrite<S> {
        let Ok(rewrite) = self.try_map(&mut |relation| Ok::<_, Infallible>(f(relation)));
        rewrite
    }

    pub fn try_map<S, E>(&self, f: &mut impl FnMut(&R) -> Result<S, E>) -> Result<Rewrite<S>, E> {
        Ok(match self {
            Rewrite::This => Rewrite::This,
            Rewrite::Computed(relation) => Rewrite::Computed(f(relation)?),
            Rewrite::FactTo { factset, computed } => Rewrite::FactTo {
                factset: f(factset)?,
                computed: f(computed)?,
            },
            Rewrite::Union(operands) => Rewrite::Union(operands.try_map_ref(|r| r.try_map(f))?),
            Rewrite::Intersection(operands) => {
                Rewrite::Intersection(operands.try_map_ref(|r| r.try_map(f))?)
            }
            Rewrite::Exclusion(base, excluded) => {
                Rewrite::Exclusion(Box::new(base.try_map(f)?), Box::new(excluded.try_map(f)?))
            }
        })
    }

    pub fn reads_this(&self) -> bool {
        self.leaves().any(|leaf| matches!(leaf, Rewrite::This))
    }

    pub fn fact_tos(&self) -> impl Iterator<Item = (&R, &R)> {
        self.leaves().filter_map(|leaf| match leaf {
            Rewrite::FactTo { factset, computed } => Some((factset, computed)),
            _ => None,
        })
    }

    pub(crate) fn leaves(&self) -> impl Iterator<Item = &Self> {
        let mut stack = vec![self];
        std::iter::from_fn(move || {
            while let Some(rewrite) = stack.pop() {
                match rewrite {
                    Rewrite::Union(operands) | Rewrite::Intersection(operands) => {
                        stack.extend(operands.iter().rev());
                    }
                    Rewrite::Exclusion(base, excluded) => {
                        stack.extend([&**excluded, &**base]);
                    }
                    leaf => return Some(leaf),
                }
            }
            None
        })
    }

    pub fn visit<'a>(&'a self, f: &mut impl FnMut(&'a R)) {
        match self {
            Rewrite::This => {}
            Rewrite::Computed(relation) => f(relation),
            Rewrite::FactTo { factset, computed } => {
                f(factset);
                f(computed);
            }
            Rewrite::Union(operands) | Rewrite::Intersection(operands) => {
                for operand in operands.iter() {
                    operand.visit(f);
                }
            }
            Rewrite::Exclusion(base, excluded) => {
                base.visit(f);
                excluded.visit(f);
            }
        }
    }
}

impl<R> Drop for Rewrite<R> {
    fn drop(&mut self) {
        let mut detached = Vec::new();
        self.detach_branches(&mut detached);
        while let Some(mut rewrite) = detached.pop() {
            rewrite.detach_branches(&mut detached);
        }
    }
}

impl<R> Rewrite<R> {
    fn detach_branches(&mut self, detached: &mut Vec<Self>) {
        let mut detach = |child: &mut Self| {
            if matches!(
                child,
                Rewrite::Union(_) | Rewrite::Intersection(_) | Rewrite::Exclusion(..)
            ) {
                detached.push(mem::replace(child, Rewrite::This));
            }
        };
        match self {
            Rewrite::This | Rewrite::Computed(_) | Rewrite::FactTo { .. } => {}
            Rewrite::Union(operands) | Rewrite::Intersection(operands) => {
                operands.items_mut().iter_mut().for_each(detach);
            }
            Rewrite::Exclusion(base, excluded) => {
                detach(base);
                detach(excluded);
            }
        }
    }
}
