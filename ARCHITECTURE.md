# Architecture

How Sungma-lang's parts fit together. The [README](README.md) says what Sungma-lang does, and [ROADMAP.md](ROADMAP.md) what comes next.

## Parts

Each part has one job, and depends only on those above it.

- `name`: the names of namespaces and relations, checked as they're parsed, and text as an error quotes it.
- `non_empty` and `problems`: a list with at least one item, and every problem with a document.
- `rewrite`: the tree a relation's rewrite is.
- `namespace`: a namespace's relations, rewrites and constraints, checked whole when it's built. It knows no other namespace, so it answers what it refers to and leaves resolving that to the caller.
- `tdl`: the parser and printer of TDL, as [the TDL specification](docs/specs/theory-documents.md) describes.

Rewrites and namespaces are generic over how relations and namespaces are named, so a caller can hold them by name or by an id of its own.

## Design decisions

- **No panics.** Failures are values, `unsafe` code is forbidden, and lints deny `unwrap`, `expect`, `panic!` and indexing, tests included.
