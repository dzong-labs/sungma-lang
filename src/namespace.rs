use std::{
    cell::LazyCell,
    collections::{HashMap, HashSet, VecDeque, hash_map::Entry},
    fmt::{self, Display},
    hash::Hash,
    num::NonZeroUsize,
    ops::ControlFlow,
    sync::Arc,
};

use thiserror::Error;

use crate::{name::quote, problems::Problems, rewrite::Rewrite};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct RewriteDepth(usize);

impl RewriteDepth {
    pub const MAX: Self = Self(100);

    pub fn new(levels: usize) -> Option<Self> {
        (levels <= Self::MAX.0).then_some(Self(levels))
    }

    pub const fn levels(self) -> usize {
        self.0
    }
}

impl Default for RewriteDepth {
    fn default() -> Self {
        Self::MAX
    }
}

pub const IDENTITY: &str = "@identity";

#[derive(Debug, Error, PartialEq, Eq)]
pub enum NamespaceError {
    #[error("a rewrite tree deeper than {0} levels is refused")]
    TooDeep(usize),
    #[error("relation '{0}' is declared more than once")]
    DuplicateRelation(String),
    #[error("relation '{relation}' references '{target}', which the namespace doesn't declare")]
    DanglingReference { relation: String, target: String },
    #[error("rewrite cycle: {}", .path.join(" -> "))]
    RewriteCycle { path: Vec<String> },
    #[error("relation '{0}' reads 'this' and declares no constraints")]
    Unconstrained(String),
    #[error("relation '{0}' declares constraints and doesn't read 'this'")]
    ConstrainedComputed(String),
    #[error("relation '{relation}' declares constraint '{constraint}' more than once")]
    DuplicateConstraint {
        relation: String,
        constraint: String,
    },
    #[error(
        "relation '{relation}' has constraint '{constraint}', whose namespace doesn't declare its relation"
    )]
    UndeclaredConstraint {
        relation: String,
        constraint: String,
    },
    #[error(
        "relation '{relation}' follows '{followed}', which namespace '{namespace}' doesn't declare"
    )]
    UndeclaredFollowed {
        relation: String,
        namespace: String,
        followed: String,
    },
    #[error("two relations are mapped to '{0}'")]
    RelationsMappedAlike(String),
    #[error("two namespaces are mapped to '{0}'")]
    NamespacesMappedAlike(String),
    #[error("more than {0} problems, the rest not listed")]
    TooManyProblems(usize),
}

#[derive(Debug, Error, PartialEq, Eq)]
#[error("{error}")]
pub struct Problem {
    pub at: usize,
    pub error: NamespaceError,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Constraint<N, R> {
    Identity,
    Resource(N),
    Subjectset(N, R),
}

impl<N, R> Constraint<N, R> {
    pub fn namespace(&self) -> Option<&N> {
        match self {
            Constraint::Identity => None,
            Constraint::Resource(namespace) | Constraint::Subjectset(namespace, _) => {
                Some(namespace)
            }
        }
    }

    pub fn try_map<M, S, E>(
        &self,
        namespace: &mut impl FnMut(&N) -> Result<M, E>,
        relation: &mut impl FnMut(&R) -> Result<S, E>,
    ) -> Result<Constraint<M, S>, E> {
        Ok(match self {
            Constraint::Identity => Constraint::Identity,
            Constraint::Resource(name) => Constraint::Resource(namespace(name)?),
            Constraint::Subjectset(name, set) => {
                Constraint::Subjectset(namespace(name)?, relation(set)?)
            }
        })
    }
}

impl<N: Display, R: Display> Display for Constraint<N, R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Constraint::Identity => f.write_str(IDENTITY),
            Constraint::Resource(namespace) => namespace.fmt(f),
            Constraint::Subjectset(namespace, relation) => write!(f, "{namespace}#{relation}"),
        }
    }
}

pub type Declared<R, N> = (R, Rewrite<R>, Vec<Constraint<N, R>>);

#[derive(Debug)]
struct Relation<R, N> {
    name: R,
    rewrite: Arc<Rewrite<R>>,
    constraints: Vec<Constraint<N, R>>,
}

#[derive(Debug)]
pub struct Namespace<R, N> {
    relations: Vec<Relation<R, N>>,
    index: HashMap<R, usize>,
}

impl<R, N> Namespace<R, N>
where
    R: Eq + Hash + Clone + Display,
    N: Eq + Hash + Clone + Display,
{
    pub fn new(relations: Vec<Declared<R, N>>) -> Result<Self, Problems<Problem>> {
        Self::with_depth(relations, RewriteDepth::default())
    }

    pub fn with_depth(
        relations: Vec<Declared<R, N>>,
        depth: RewriteDepth,
    ) -> Result<Self, Problems<Problem>> {
        let index = first_declarations(&relations);
        let problems = problems(&relations, &index, depth.levels());
        if !problems.is_empty() {
            return Err(Problems(problems));
        }
        Ok(Self::assembled(relations, index))
    }

    pub(crate) fn with_own_references(
        relations: Vec<Declared<R, N>>,
        depth: RewriteDepth,
        own: &N,
    ) -> Result<Self, Vec<Problem>> {
        let index = first_declarations(&relations);
        let mut found = problems(&relations, &index, depth.levels());
        let namespace = Self::assembled(relations, index);
        found.extend(namespace.own_references(own));
        found.sort_by_key(|problem| problem.at);
        if found.is_empty() {
            Ok(namespace)
        } else {
            Err(found)
        }
    }

    fn assembled(relations: Vec<Declared<R, N>>, index: HashMap<R, usize>) -> Self {
        let relations = relations
            .into_iter()
            .map(|(name, rewrite, constraints)| Relation {
                name,
                rewrite: Arc::new(rewrite),
                constraints,
            })
            .collect();
        Self { relations, index }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "index holds each relation's position in relations"
    )]
    pub fn rewrite(&self, relation: &R) -> Option<&Arc<Rewrite<R>>> {
        self.index
            .get(relation)
            .map(|&at| &self.relations[at].rewrite)
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "index holds each relation's position in relations"
    )]
    pub fn constraints(&self, relation: &R) -> &[Constraint<N, R>] {
        self.index
            .get(relation)
            .map_or(&[], |&at| &self.relations[at].constraints)
    }

    pub fn relations(&self) -> impl Iterator<Item = (&R, &Rewrite<R>)> {
        self.relations
            .iter()
            .map(|relation| (&relation.name, &*relation.rewrite))
    }

    pub fn names(&self) -> Vec<&R> {
        let mut seen = HashSet::new();
        let mut names = Vec::new();
        let mut name = |relation| {
            if seen.insert(relation) {
                names.push(relation);
            }
        };
        for relation in &self.relations {
            name(&relation.name);
            relation.rewrite.visit(&mut name);
            for constraint in &relation.constraints {
                if let Constraint::Subjectset(_, set) = constraint {
                    name(set);
                }
            }
        }
        names
    }

    pub fn namespaces(&self) -> Vec<&N> {
        let mut seen = HashSet::new();
        self.relations
            .iter()
            .flat_map(|relation| &relation.constraints)
            .filter_map(Constraint::namespace)
            .filter(|namespace| seen.insert(*namespace))
            .collect()
    }

    pub fn namespaces_of_referenced_relations(&self) -> Vec<&N> {
        let mut seen = HashSet::new();
        let mut factsets = HashSet::new();
        let mut referenced = Vec::new();
        let mut add = |namespace| {
            if seen.insert(namespace) {
                referenced.push(namespace);
            }
        };
        for relation in &self.relations {
            for constraint in &relation.constraints {
                if let Constraint::Subjectset(namespace, _) = constraint {
                    add(namespace);
                }
            }
            for (factset, _) in relation.rewrite.fact_tos() {
                if !factsets.insert(factset) {
                    continue;
                }
                let constraints = self.constraints(factset).iter();
                constraints
                    .filter_map(Constraint::namespace)
                    .for_each(&mut add);
            }
        }
        referenced
    }

    pub fn map<S, M>(
        &self,
        mut relation: impl FnMut(&R) -> S,
        mut namespace: impl FnMut(&N) -> M,
    ) -> Result<Namespace<S, M>, NamespaceError>
    where
        S: Eq + Hash + Clone + Display,
        M: Eq + Hash + Clone + Display,
    {
        self.try_map(
            |name| Ok(relation(name)),
            |name| Ok::<_, NamespaceError>(namespace(name)),
        )
    }

    pub fn try_map<S, M, E>(
        &self,
        relation: impl FnMut(&R) -> Result<S, E>,
        namespace: impl FnMut(&N) -> Result<M, E>,
    ) -> Result<Namespace<S, M>, E>
    where
        S: Eq + Hash + Clone + Display,
        M: Eq + Hash + Clone + Display,
        E: From<NamespaceError>,
    {
        let mut relation = one_to_one(relation, NamespaceError::RelationsMappedAlike);
        let mut namespace = one_to_one(namespace, NamespaceError::NamespacesMappedAlike);
        let relations = self
            .relations
            .iter()
            .map(|declared| {
                let name = relation(&declared.name)?;
                let rewrite = declared.rewrite.try_map(&mut relation)?;
                let constraints = declared
                    .constraints
                    .iter()
                    .map(|constraint| constraint.try_map(&mut namespace, &mut relation))
                    .collect::<Result<_, E>>()?;
                Ok(Relation {
                    name,
                    rewrite: Arc::new(rewrite),
                    constraints,
                })
            })
            .collect::<Result<Vec<_>, E>>()?;
        let index = relations
            .iter()
            .enumerate()
            .map(|(at, relation)| (relation.name.clone(), at))
            .collect();
        Ok(Namespace { relations, index })
    }

    pub fn references(
        &self,
        own: &N,
        declares: impl Fn(&N, &R) -> Option<bool>,
        max_problems: NonZeroUsize,
    ) -> Vec<Problem> {
        self.references_to(own, declares, |_| true, max_problems)
    }

    pub fn own_references(&self, own: &N) -> Vec<Problem> {
        self.references_to(
            own,
            |_, _| None,
            |namespace| namespace == own,
            NonZeroUsize::MAX,
        )
    }

    fn references_to(
        &self,
        own: &N,
        declares: impl Fn(&N, &R) -> Option<bool>,
        followed_into: impl Fn(&N) -> bool,
        max_problems: NonZeroUsize,
    ) -> Vec<Problem> {
        let undeclared = |namespace: &N, relation: &R| {
            let declared = if namespace == own {
                Some(self.index.contains_key(relation))
            } else {
                declares(namespace, relation)
            };
            declared == Some(false)
        };
        let factset_namespaces: HashMap<&R, Vec<&N>> = self
            .relations
            .iter()
            .rev()
            .map(|declared| {
                let mut seen = HashSet::new();
                let namespaces = declared
                    .constraints
                    .iter()
                    .filter_map(Constraint::namespace)
                    .filter(|namespace| followed_into(namespace))
                    .filter(|namespace| seen.insert(*namespace))
                    .collect();
                (&declared.name, namespaces)
            })
            .collect();
        let mut namespaces_lacking: HashMap<(&R, &R), Vec<&N>> = HashMap::new();
        let mut problems = Vec::new();
        let mut refused = HashSet::new();
        let mut reported = HashSet::new();
        for (at, declared) in self.relations.iter().enumerate() {
            let name = LazyCell::new(|| quote(&declared.name.to_string()));
            let first = self.index.get(&declared.name).copied().unwrap_or(at);
            for constraint in &declared.constraints {
                if let Constraint::Subjectset(namespace, relation) = constraint
                    && undeclared(namespace, relation)
                    && refused.insert((first, constraint))
                {
                    let error = NamespaceError::UndeclaredConstraint {
                        relation: name.clone(),
                        constraint: quote(&constraint.to_string()),
                    };
                    if push_within(&mut problems, max_problems, at, error).is_break() {
                        return problems;
                    }
                }
            }
            let mut walked = HashSet::new();
            for (factset, computed) in declared.rewrite.fact_tos() {
                if !walked.insert((factset, computed)) {
                    continue;
                }
                let namespaces = namespaces_lacking
                    .entry((factset, computed))
                    .or_insert_with(|| {
                        let namespaces = factset_namespaces
                            .get(factset)
                            .into_iter()
                            .flatten()
                            .copied();
                        namespaces
                            .filter(|namespace| undeclared(namespace, computed))
                            .collect()
                    });
                for &namespace in namespaces.iter() {
                    if reported.insert((first, namespace, computed)) {
                        let error = NamespaceError::UndeclaredFollowed {
                            relation: name.clone(),
                            namespace: quote(&namespace.to_string()),
                            followed: quote(&computed.to_string()),
                        };
                        if push_within(&mut problems, max_problems, at, error).is_break() {
                            return problems;
                        }
                    }
                }
            }
        }
        problems
    }
}

fn push_within(
    problems: &mut Vec<Problem>,
    max_problems: NonZeroUsize,
    at: usize,
    error: NamespaceError,
) -> ControlFlow<()> {
    if problems.len() == max_problems.get() {
        let error = NamespaceError::TooManyProblems(max_problems.get());
        problems.push(Problem { at, error });
        return ControlFlow::Break(());
    }
    problems.push(Problem { at, error });
    ControlFlow::Continue(())
}

fn first_declarations<R: Eq + Hash + Clone, N>(relations: &[Declared<R, N>]) -> HashMap<R, usize> {
    let mut index = HashMap::new();
    for (at, (relation, ..)) in relations.iter().enumerate() {
        index.entry(relation.clone()).or_insert(at);
    }
    index
}

fn one_to_one<A, B, E>(
    mut map: impl FnMut(&A) -> Result<B, E>,
    mapped_alike: fn(String) -> NamespaceError,
) -> impl FnMut(&A) -> Result<B, E>
where
    A: Eq + Hash + Clone,
    B: Eq + Hash + Clone + Display,
    E: From<NamespaceError>,
{
    let mut known = HashMap::new();
    let mut taken = HashSet::new();
    move |name: &A| {
        if let Some(mapped) = known.get(name) {
            return Ok(B::clone(mapped));
        }
        let mapped = map(name)?;
        if !taken.insert(mapped.clone()) {
            return Err(mapped_alike(quote(&mapped.to_string())).into());
        }
        known.insert(name.clone(), mapped.clone());
        Ok(mapped)
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "every position is below relations.len(), and a cycle starts and ends at its root"
)]
fn problems<R: Eq + Hash + Display, N: Eq + Hash + Display>(
    relations: &[Declared<R, N>],
    first_declarations: &HashMap<R, usize>,
    depth: usize,
) -> Vec<Problem> {
    let mut problems = Vec::new();
    let mut problem = |at, error| problems.push(Problem { at, error });
    for (at, (relation, ..)) in relations.iter().enumerate() {
        if first_declarations.get(relation) != Some(&at) {
            let name = quote(&relation.to_string());
            problem(at, NamespaceError::DuplicateRelation(name));
        }
    }
    let mut edges = vec![Vec::new(); relations.len()];
    for (at, (relation, rewrite, constraints)) in relations.iter().enumerate() {
        let name = LazyCell::new(|| quote(&relation.to_string()));
        for constraint in repeated(constraints) {
            let error = NamespaceError::DuplicateConstraint {
                relation: name.clone(),
                constraint: quote(&constraint.to_string()),
            };
            problem(at, error);
        }
        if let Err(error) = check_depth(rewrite, 1, depth) {
            problem(at, error);
            continue;
        }
        let mut computed = Vec::new();
        let mut factsets = Vec::new();
        for leaf in rewrite.leaves() {
            match leaf {
                Rewrite::Computed(target) => computed.push(target),
                Rewrite::FactTo { factset, .. } => factsets.push(factset),
                _ => {}
            }
        }
        let reads_this = rewrite.reads_this();
        if reads_this && constraints.is_empty() {
            problem(at, NamespaceError::Unconstrained(name.clone()));
        } else if !reads_this && !constraints.is_empty() {
            problem(at, NamespaceError::ConstrainedComputed(name.clone()));
        }
        let mut dangling = HashSet::new();
        for target in computed.iter().chain(&factsets) {
            if !first_declarations.contains_key(target) && dangling.insert(*target) {
                problem(
                    at,
                    NamespaceError::DanglingReference {
                        relation: name.clone(),
                        target: quote(&target.to_string()),
                    },
                );
            }
        }
        if first_declarations.get(relation) == Some(&at) {
            edges[at] = computed
                .iter()
                .filter_map(|target| first_declarations.get(target).copied())
                .collect();
        }
    }
    let mut components = StronglyConnectedComponents::new(&edges);
    for at in 0..relations.len() {
        components.visit(at);
    }
    for cycle in components.cycles {
        let path = cycle
            .iter()
            .map(|&at| quote(&relations[at].0.to_string()))
            .collect();
        problem(cycle[0], NamespaceError::RewriteCycle { path });
    }
    problems.sort_by_key(|problem| problem.at);
    problems
}

fn repeated<N: Eq + Hash, R: Eq + Hash>(
    constraints: &[Constraint<N, R>],
) -> impl Iterator<Item = &Constraint<N, R>> {
    let mut seen = HashSet::new();
    let mut twice = HashSet::new();
    constraints
        .iter()
        .filter(move |constraint| !seen.insert(*constraint) && twice.insert(*constraint))
}

fn check_depth<R>(rewrite: &Rewrite<R>, level: usize, depth: usize) -> Result<(), NamespaceError> {
    if level > depth {
        return Err(NamespaceError::TooDeep(depth));
    }
    match rewrite {
        Rewrite::This | Rewrite::Computed(_) | Rewrite::FactTo { .. } => Ok(()),
        Rewrite::Union(operands) | Rewrite::Intersection(operands) => operands
            .iter()
            .try_for_each(|operand| check_depth(operand, level + 1, depth)),
        Rewrite::Exclusion(base, excluded) => {
            check_depth(base, level + 1, depth)?;
            check_depth(excluded, level + 1, depth)
        }
    }
}

struct StronglyConnectedComponents<'e> {
    edges: &'e [Vec<usize>],
    met: Vec<Option<usize>>,
    low: Vec<usize>,
    open: Vec<usize>,
    on_open: Vec<bool>,
    count: usize,
    cycles: Vec<Vec<usize>>,
}

#[expect(
    clippy::indexing_slicing,
    reason = "every position is below edges.len(), the length of each table"
)]
impl<'e> StronglyConnectedComponents<'e> {
    fn new(edges: &'e [Vec<usize>]) -> Self {
        Self {
            edges,
            met: vec![None; edges.len()],
            low: vec![0; edges.len()],
            open: Vec::new(),
            on_open: vec![false; edges.len()],
            count: 0,
            cycles: Vec::new(),
        }
    }

    fn visit(&mut self, start: usize) {
        if self.met[start].is_some() {
            return;
        }
        let edges = self.edges;
        let mut path = Vec::new();
        let mut entering = Some(start);
        loop {
            if let Some(at) = entering.take() {
                self.met[at] = Some(self.count);
                self.low[at] = self.count;
                self.count += 1;
                self.open.push(at);
                self.on_open[at] = true;
                path.push((at, edges[at].iter()));
            }
            let Some((at, rest)) = path.last_mut() else {
                return;
            };
            let at = *at;
            if let Some(&target) = rest.next() {
                match self.met[target] {
                    None => entering = Some(target),
                    Some(met) if self.on_open[target] => self.low[at] = self.low[at].min(met),
                    Some(_) => {}
                }
                continue;
            }
            path.pop();
            if let Some((parent, _)) = path.last() {
                self.low[*parent] = self.low[*parent].min(self.low[at]);
            }
            if Some(self.low[at]) == self.met[at] {
                self.close_component(at);
            }
        }
    }

    fn close_component(&mut self, root: usize) {
        let mut members = HashSet::new();
        while let Some(member) = self.open.pop() {
            self.on_open[member] = false;
            members.insert(member);
            if member == root {
                break;
            }
        }
        if let Some(cycle) = shortest_cycle_through(self.edges, root, &members) {
            self.cycles.push(cycle);
        }
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "every position is below edges.len()"
)]
fn shortest_cycle_through(
    edges: &[Vec<usize>],
    root: usize,
    members: &HashSet<usize>,
) -> Option<Vec<usize>> {
    let mut from = HashMap::new();
    let mut queue = VecDeque::from([root]);
    while let Some(at) = queue.pop_front() {
        for &target in &edges[at] {
            if target == root {
                let mut path = vec![at];
                let mut step = at;
                while let Some(&previous) = from.get(&step) {
                    path.push(previous);
                    step = previous;
                }
                path.reverse();
                path.push(root);
                return Some(path);
            }
            if !members.contains(&target) {
                continue;
            }
            if let Entry::Vacant(entry) = from.entry(target) {
                entry.insert(at);
                queue.push_back(target);
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rewrite::Rewrite::{Computed, This};

    type TestResult<T = ()> = Result<T, Box<dyn std::error::Error + Send + Sync>>;

    fn stored(relation: i32) -> Declared<i32, &'static str> {
        (relation, This, vec![Constraint::Identity])
    }

    #[test]
    fn mapping_keeps_order_rewrites_and_constraints() -> TestResult {
        let namespace = Namespace::new(vec![
            (2, This, vec![Constraint::Subjectset("group", 1)]),
            (0, Computed(2), vec![]),
            stored(1),
        ])?;
        let mapped = namespace.map(|relation| relation + 10, |namespace| namespace.len())?;
        let order: Vec<_> = mapped.relations().map(|(relation, _)| *relation).collect();
        assert_eq!(order, [12, 10, 11]);
        assert_eq!(
            mapped.rewrite(&10).map(|rewrite| &**rewrite),
            Some(&Computed(12))
        );
        assert!(mapped.rewrite(&0).is_none());
        assert_eq!(mapped.constraints(&12), [Constraint::Subjectset(5, 11)]);
        assert_eq!(mapped.constraints(&10), []);
        assert_eq!(mapped.constraints(&0), []);
        Ok(())
    }

    #[test]
    fn each_name_is_mapped_once() -> TestResult {
        let namespace = Namespace::new(vec![
            (
                0,
                This,
                vec![Constraint::Resource("a"), Constraint::Subjectset("a", 0)],
            ),
            (1, Computed(0), vec![]),
        ])?;
        let (mut relations, mut namespaces) = (0, 0);
        let mapped = namespace.map(
            |_| {
                relations += 1;
                relations
            },
            |_| {
                namespaces += 1;
                namespaces
            },
        )?;
        assert_eq!((relations, namespaces), (2, 1));
        assert_eq!(
            mapped.rewrite(&2).map(|rewrite| &**rewrite),
            Some(&Computed(1))
        );
        assert_eq!(
            mapped.constraints(&1),
            [Constraint::Resource(1), Constraint::Subjectset(1, 1)]
        );
        Ok(())
    }

    #[test]
    fn a_cycle_of_two_relations_is_refused() {
        let cycle =
            Namespace::<i32, &str>::new(vec![(0, Computed(1), vec![]), (1, Computed(0), vec![])]);
        assert!(cycle.is_err());
    }

    #[test]
    fn mapping_two_relations_alike_is_refused() -> TestResult {
        let namespace = Namespace::new(vec![stored(0), stored(1)])?;
        assert_eq!(
            namespace
                .map(|_| 0, |namespace| *namespace)
                .err()
                .ok_or("mapped")?,
            NamespaceError::RelationsMappedAlike("0".to_owned())
        );
        Ok(())
    }

    #[test]
    fn a_failed_mapping_stops_at_its_error() -> TestResult {
        let namespace = Namespace::new(vec![(0, This, vec![Constraint::Resource("a")])])?;
        let mapped = namespace.try_map(
            |relation| Ok(*relation),
            |_| Err::<i32, _>(NamespaceError::TooDeep(1)),
        );
        assert_eq!(mapped.err().ok_or("mapped")?, NamespaceError::TooDeep(1));
        Ok(())
    }
}
