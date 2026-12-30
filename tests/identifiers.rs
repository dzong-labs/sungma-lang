use std::{
    collections::HashMap,
    pin::pin,
    sync::Mutex,
    task::{Context, Poll, Waker},
};

use sungma_lang::{
    identifiers::{IdentifierError, Identifiers},
    namespace::{Constraint, Namespace},
    nonempty,
    rewrite::Rewrite::{Computed, Exclusion, FactTo, Intersection, This, Union},
    tdl::parse_one,
};

type TestResult<T = ()> = Result<T, Box<dyn std::error::Error + Send + Sync>>;

const DOCUMENT: &str = "namespace: file
  parent<folder>
  group<@identity, ..team#lead>
  viewer<group, ..group#member>: (this | (parent, reader) & (parent ! group) & (group | parent)) ! group
";

const TABLE: [(&str, u32); 9] = [
    ("parent", 1),
    ("group", 2),
    ("viewer", 3),
    ("reader", 4),
    ("lead", 5),
    ("member", 6),
    ("folder", 7),
    ("team", 8),
    ("file", 9),
];

#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
#[error("the store is away")]
struct Away;

struct Table {
    answer: Result<HashMap<String, u32>, Away>,
    asked: Mutex<Vec<Vec<String>>>,
}

impl Table {
    fn new(entries: impl IntoIterator<Item = (&'static str, u32)>) -> Self {
        let entries = entries.into_iter();
        Self {
            answer: Ok(entries.map(|(name, id)| (name.to_owned(), id)).collect()),
            asked: Mutex::default(),
        }
    }

    fn with(name: &'static str, id: u32) -> Self {
        Self::new(TABLE.into_iter().chain([(name, id)]))
    }
}

impl Identifiers for Table {
    type Error = Away;

    async fn lookup(&self, names: &[&str]) -> Result<HashMap<String, u32>, Away> {
        if let Ok(mut asked) = self.asked.lock() {
            asked.push(names.iter().map(|name| (*name).to_owned()).collect());
        }
        self.answer.clone()
    }
}

fn ready<T>(future: impl Future<Output = T> + Send) -> TestResult<T> {
    match pin!(future).poll(&mut Context::from_waker(Waker::noop())) {
        Poll::Ready(output) => Ok(output),
        Poll::Pending => Err("the future isn't ready".into()),
    }
}

type Mapped = Result<(u32, Namespace<u32, u32>), IdentifierError<Away>>;

fn map_file(table: &Table) -> TestResult<Mapped> {
    let file = parse_one(DOCUMENT)?;
    ready(file.relations.map_to_ids(&file.namespace, table))
}

fn refused(table: &Table) -> TestResult<IdentifierError<Away>> {
    Ok(map_file(table)?.err().ok_or("mapped")?)
}

#[test]
fn every_distinct_name_is_asked_for_in_one_call() -> TestResult {
    let table = Table::new(TABLE);
    map_file(&table)??;
    let asked = table.asked.lock().map_err(|_| "poisoned")?;
    let [names] = asked.as_slice() else {
        return Err(format!("expected one call, got {asked:?}").into());
    };
    let mut names: Vec<_> = names.iter().map(String::as_str).collect();
    names.sort_unstable();
    let mut expected: Vec<_> = TABLE.iter().map(|(name, _)| *name).collect();
    expected.sort_unstable();
    assert_eq!(names, expected);
    Ok(())
}

#[test]
fn the_tree_keeps_its_order_rewrites_and_constraints() -> TestResult {
    let (own, mapped) = map_file(&Table::new(TABLE))??;
    assert_eq!(own, 9);
    let order: Vec<_> = mapped.relations().map(|(relation, _)| *relation).collect();
    assert_eq!(order, [1, 2, 3]);
    let viewer = Exclusion(
        Box::new(Union(nonempty![
            This,
            Intersection(nonempty![
                FactTo {
                    factset: 1,
                    computed: 4
                },
                Exclusion(Box::new(Computed(1)), Box::new(Computed(2))),
                Union(nonempty![Computed(2), Computed(1)])
            ])
        ])),
        Box::new(Computed(2)),
    );
    assert_eq!(mapped.rewrite(&3).map(|rewrite| &**rewrite), Some(&viewer));
    assert_eq!(mapped.constraints(&1), [Constraint::Resource(7)]);
    assert_eq!(
        mapped.constraints(&2),
        [Constraint::Identity, Constraint::Subjectset(8, 5)]
    );
    assert_eq!(
        mapped.constraints(&3),
        [Constraint::Resource(2), Constraint::Subjectset(2, 6)]
    );
    Ok(())
}

#[test]
fn entries_not_asked_for_are_ignored() -> TestResult {
    let (_, mapped) = map_file(&Table::with("owner", 1))??;
    assert_eq!(mapped.relations().count(), 3);
    Ok(())
}

#[test]
fn a_missing_name_is_refused() -> TestResult {
    for (missing, _) in TABLE {
        let table = Table::new(TABLE.into_iter().filter(|(name, _)| *name != missing));
        let error = refused(&table)?;
        assert_eq!(error, IdentifierError::Missing(missing.to_owned()));
        assert_eq!(error.to_string(), format!("name '{missing}' has no id"));
    }
    Ok(())
}

#[test]
fn two_names_with_one_id_are_refused() -> TestResult {
    for (first, second, id) in [
        ("parent", "reader", 1),
        ("folder", "team", 7),
        ("viewer", "team", 3),
        ("file", "folder", 9),
    ] {
        let error = refused(&Table::with(second, id))?;
        assert_eq!(
            error.to_string(),
            format!("names '{first}' and '{second}' have the same id, {id}")
        );
        assert_eq!(
            error,
            IdentifierError::SharedId {
                first: first.to_owned(),
                second: second.to_owned(),
                id,
            }
        );
    }
    Ok(())
}

#[test]
fn the_error_of_the_lookup_reaches_the_caller() -> TestResult {
    let table = Table {
        answer: Err(Away),
        asked: Mutex::default(),
    };
    let error = refused(&table)?;
    assert_eq!(error.to_string(), "the store is away");
    assert_eq!(error, IdentifierError::Lookup(Away));
    Ok(())
}
