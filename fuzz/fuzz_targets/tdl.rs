#![no_main]

use libfuzzer_sys::fuzz_target;
use sungma_lang::tdl::{self, NamespaceDocument};

fn print(documents: &[NamespaceDocument]) -> String {
    let namespaces: Vec<_> = documents
        .iter()
        .map(|document| (&document.namespace, &document.relations))
        .collect();
    tdl::print(&namespaces)
}

fn declared(documents: &[NamespaceDocument]) -> Vec<String> {
    let mut declared: Vec<_> = documents
        .iter()
        .flat_map(|document| {
            document.relations.relations().map(|(name, rewrite)| {
                let mut constraints = document.relations.constraints(name).to_vec();
                constraints.sort();
                format!("{} {name} {rewrite:?} {constraints:?}", document.namespace)
            })
        })
        .collect();
    declared.extend(
        documents
            .iter()
            .map(|document| document.namespace.to_string()),
    );
    declared.sort();
    declared
}

fuzz_target!(|data: &[u8]| {
    let Ok(text) = std::str::from_utf8(data) else {
        return;
    };
    let Ok(tdl::Parsed { namespaces: parsed, .. }) = tdl::parse(text) else {
        return;
    };
    let printed = print(&parsed);
    let again = tdl::parse(&printed)
        .expect("printed namespaces parse")
        .namespaces;
    assert_eq!(declared(&again), declared(&parsed));
    assert_eq!(print(&again), printed);
});
