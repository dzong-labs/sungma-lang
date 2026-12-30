# Architecture

How Sungma-lang's parts fit together. The [README](README.md) says what Sungma-lang does, and [ROADMAP.md](ROADMAP.md) what comes next. [The threat model](docs/notes/threat-model.md) says what each input may control.

## Parts

Each part has one job, and depends only on those above it.

- `name`: the names of namespaces and relations, checked as they're parsed, and text as an error quotes it.
- `non_empty` and `problems`: a list with at least one item, every problem with a document, and the most errors and warnings reported.
- `rewrite`: the tree a relation's rewrite is.
- `namespace`: a namespace's relations, rewrites and constraints, checked whole when it's built. It knows no other namespace, so it answers what it refers to and leaves resolving that to the caller.
- `identifiers`: maps a namespace in names to one in ids, with ids from a lookup the caller injects.
- `compiler`: a rewrite that holds ids as bytecode, and bytecode as bytes, as [the compiler's guarantees](docs/compiler-assume-guarantee.md) describe.
- `tdl`: the parser and printer of TDL, as [the TDL specification](docs/specs/theory-documents.md) and [their guarantees](docs/parser-assume-guarantee.md) describe.

Rewrites and namespaces are generic over how relations and namespaces are named, so a caller can hold them by name or by an id of its own.

## Names

- A quote escapes what the standard library escapes when it shows a character for debugging, bar backslash and quote marks, plus the blank characters the library leaves as they are.
- `new_unchecked` is for a trusted source, such as storage, which holds only names checked on the way in.

## Rewrites

- A rewrite's leaves are walked, and a rewrite is printed, each with a stack of its own, so neither can overflow the call stack on a tree of any depth.

## Namespaces

- A cycle of computed subjectsets comes back to its relation without reading a fact, so it can never establish a membership. A cycle through a fact-to-subjectset reads a fact at each step, so it's left to evaluation.
- A cycle's error names its first 10 relations and counts the rest, since one cycle can hold every relation of a namespace.
- A namespace may declare no relations. Its resources are then only subjects of facts in other namespaces, as a `user` type is in other ReBAC models.
- Checking is linear in the size of a namespace, taking hashing as constant, plus `p log p` to sort `p` problems, since namespaces are untrusted input. Each rewrite is walked a fixed number of times, and a cycle's shortest path is searched for only within its own strongly connected component.
- The depth check stops at the limit and the cycle search keeps its own stack, so neither overflows the call stack on a deeper tree or a long chain. Cloning, comparing, mapping or listing the names of a tree recurses to its full depth. Dropping one keeps a stack of its own, so a tree built in code and refused for its depth can't overflow the call stack.
- The depth limit is 100, so no namespace holds a deeper tree. In a debug build, parsing or mapping a namespace at the limit fits a 2 MiB thread stack.
- Mapping a namespace swaps its names for ids, or ids for names. Each distinct name is asked for once, so every reference gets the same answer and none is left dangling. Each rewrite keeps its shape. A mapping is refused if it maps two relations to one, or two namespaces to one. That could declare a relation or a constraint twice, or merge two namespaces. This covers relations named only in a constraint or a fact-to-subjectset.
- `references` answers for a namespace's references to itself. It asks the caller whether another namespace declares a relation a subjectset constraint names, and leaves a namespace the caller doesn't know to be checked elsewhere.
- A factset whose constraints name the namespace itself needs the computed subjectset declared there. A computed subjectset is never looked for in another namespace.
- `references` stops at 50 problems, which keeps a refusal short. There can be one for each constraint and each computed subjectset written. A list cut short holds 50 problems and then `TooManyProblems`, at the relation of the first one left out.
- `Namespace::new` cuts its list short in the same way, with `TooManyProblems` at the relation of the 51st problem.
- The parser runs `references`, knowing no other namespace, whether or not the other checks pass, so one failed check can't hide another. A factset declared twice is read from its first declaration, and each of these problems is reported once for a relation name.

## Ids

- Parsing and compiling don't see the lookup, `Identifiers`.
- Parsing and mapping are separate calls, so a caller can refuse a document before it creates ids for it.
- There is one table for every name. A relation and a namespace with the same text share one id, since the tree says which an id is.
- Every distinct name is asked for in one call, the namespace's own included. A table can't come back in the wrong order, as a list of ids could.
- A table that lacks a name is refused, and so is one that gives two names one id, even a relation and a namespace. Entries that weren't asked for are ignored.

## Compiler

- It keeps a stack of its own, as [the proved model](proofs/README.md) does, so no depth of tree overflows the call stack. The stack borrows the tree.
- A count is checked when its union or intersection is opened. A refusal gives no list.
- sungma-check owns the format. The compiler gives plain integers and holds the opcodes itself, so it depends on nothing of sungma-check.
- It compiles one rewrite. The caller goes through a namespace's relations.

## Parser

- Parsing is linear in the length of a document: one pass lexes it, one parses it, and each namespace gets the linear checks.
- A character no token starts with joins the name it's written against, so a malformed name is refused whole.
- The lexer skips comments, and notes each character a comment may not hold, up to 51 of them. Those errors join the others only after reading. Reading stops once there are more than 50 errors, so added sooner, they could hide an earlier error. They name no namespace.
- A rewrite is parsed from its own relation's lexemes only, so the next relation reads as the end.
- The depth limit is held while the tree is built, and parentheses are counted apart from levels, since they add no level to the tree. No rewrite, however long, builds a deeper tree or recurses deeper than the limit.
- A constraint list is closed when a `>` comes before the next `<`, header or end. A closed list holds no relation, so a name followed by `:` in it is a bad constraint. In a list left open, such a name starts the next relation. A `<` inside a list leaves it open, so `o<group<member>>` reads `group` as a relation. Each list's look ahead stops at the next `<`, so it stays linear.
- Errors in a namespace with no full name, for want of its own name or its theory's, name no namespace. Under a theory with no name, a constraint written with `..` keeps the `..` in its name, so it never equals a name written without it. Under a theory with no usable name, two namespaces are the same only within one section.
- A relation that fails is still declared, with constraints that agree with its rewrite, so the namespace reports nothing more about it.
- A namespace's checks run after its syntax errors, so errors are sorted by place once, at the end, and then cut to 50. Errors at the same place keep the order they were found in. All of one namespace's errors are held until then, and reading stops at the next header.
- Under a theory whose name failed, names are checked as written and kept unchecked. The document is refused, so they never leave the parser. Only as much of the failed name is kept as a quote can show, since it's copied before every name under it.
- `parse` gives the first 50 warnings and then `TooManyWarnings`, which has no place, so a warning's place is optional. A constraint that names a namespace outside the document is known only at the end, so up to 51 of those join the others, and they're sorted once.
- `parse_one` reads a document of one namespace and leaves out its warnings. A caller that wants them uses `parse`.
- The parser has no size limit. Limiting a request's size is the edge's job, and a stored version is read back whatever its size.

## Design decisions

- **No panics.** Failures are values, `unsafe` code is forbidden, and lints deny `unwrap`, `expect`, `panic!` and indexing, tests included.
