use std::collections::{HashMap, HashSet};

use thiserror::Error;

use crate::{
    name::{NamespaceName, RelationName, quote},
    namespace::{Namespace, NamespaceError},
};

pub trait Identifiers {
    type Error: std::error::Error;

    fn lookup(
        &self,
        names: &[&str],
    ) -> impl Future<Output = Result<HashMap<String, u32>, Self::Error>> + Send;
}

#[derive(Debug, Error, PartialEq, Eq)]
pub enum IdentifierError<E> {
    #[error(transparent)]
    Lookup(E),
    #[error("name '{0}' has no id")]
    Missing(String),
    #[error("names '{first}' and '{second}' have the same id, {id}")]
    SharedId {
        first: String,
        second: String,
        id: u32,
    },
    #[error(transparent)]
    Namespace(#[from] NamespaceError),
}

impl Namespace<RelationName, NamespaceName> {
    pub async fn map_to_ids<I: Identifiers>(
        &self,
        own: &NamespaceName,
        identifiers: &I,
    ) -> Result<(u32, Namespace<u32, u32>), IdentifierError<I::Error>> {
        let names = self.distinct_names(own);
        let table = identifiers
            .lookup(&names)
            .await
            .map_err(IdentifierError::Lookup)?;
        let id = |name: &str| {
            table
                .get(name)
                .copied()
                .ok_or_else(|| IdentifierError::Missing(quote(name)))
        };
        one_id_each(&names, id)?;
        let namespace = self.try_map(
            |relation| id(relation.as_str()),
            |namespace| id(namespace.as_str()),
        )?;
        Ok((id(own.as_str())?, namespace))
    }

    fn distinct_names<'a>(&'a self, own: &'a NamespaceName) -> Vec<&'a str> {
        let mut seen = HashSet::new();
        let relations = self.names().into_iter().map(RelationName::as_str);
        let namespaces = self.namespaces().into_iter().map(NamespaceName::as_str);
        std::iter::once(own.as_str())
            .chain(relations)
            .chain(namespaces)
            .filter(|name| seen.insert(*name))
            .collect()
    }
}

fn one_id_each<E>(
    names: &[&str],
    id: impl Fn(&str) -> Result<u32, IdentifierError<E>>,
) -> Result<(), IdentifierError<E>> {
    let mut named = HashMap::with_capacity(names.len());
    for name in names {
        let id = id(name)?;
        if let Some(first) = named.insert(id, name) {
            return Err(IdentifierError::SharedId {
                first: quote(first),
                second: quote(name),
                id,
            });
        }
    }
    Ok(())
}
