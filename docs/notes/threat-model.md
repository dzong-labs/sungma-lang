---
title: Each input to Sungma-lang is trusted only as far as its source
type: note
summary: A document's author is untrusted; the caller, the id lookup, the dependencies and the build are trusted, each for what it alone can get wrong. The note says what each threat to the parser and the compiler meets, what nothing in the crate stops, and who owns that.
status: evolving
created: 2026-12-30
---

# Each input to Sungma-lang is trusted only as far as its source

Sungma-lang turns a TDL document into namespaces, maps their names to ids, and compiles each rewrite to the bytecode Check evaluates. This says what each input may control. A review asks of each change whether it lets a source control more than its row allows. The note changes with the code that handles these inputs.

PG, PA and PE are the guarantees, assumptions and edge cases of [the parser and printer](../parser-assume-guarantee.md). CG, CA and CE are those of [the compiler](../compiler-assume-guarantee.md).

## What is protected

- **Verdicts.** The bytecode Check evaluates means what the author of the document wrote. A rewrite read wrong, or compiled wrong, grants or denies access wrongly.
- **The process.** No input crashes the process that parses and compiles, or costs it more than its size.
- **Logs, terminals and UIs.** Text from a document can't pass for part of a message.
- **Releases.** What is signed is what `main` holds, built with the dependencies it names.

The crate holds no secrets, keeps no state, and reads nothing but what it is given.

## Inputs

| Source | Trust | What it may control |
| --- | --- | --- |
| Document's author | None | Every character of the document: its length, names, nesting, comments, namespaces and rewrites. |
| Caller | Full | Which text is parsed and how long it is, the thread's stack and memory, namespaces and rewrites built in code, names made with `new_unchecked`, the name of the namespace being mapped, and what is done with errors, warnings and bytecode. |
| Id lookup | Full for which id a name has | The table of ids, its error, and how long it takes. |
| Dependencies | Full | Code in the built crate, and code that runs while it is compiled. |
| Build and release | Full | The source, the toolchain, the workflows and the files of a release. |

## The document

### Resource use

| Threat | What stops it | Shown by |
| --- | --- | --- |
| A very long document | PG7 keeps time and memory in line with the length. The length has no limit in the crate: PA1: the edge, the service's entry point, limits it. | `a_document_has_no_size_limit`, `the_printer_has_no_size_limit` |
| Deep nesting, or many parentheses | A depth limit of 100, held while the tree is built, with parentheses counted apart. PG1, PG7, PE9. PA2 asks for 2 MiB of stack. | `the_depth_limit_fits_a_small_stack`, `the_depth_limit_holds_for_levels_and_for_parentheses`, `the_depth_limit_counts_every_kind_of_level` |
| A long chain of computed subjectsets, or a large cycle | The cycle search keeps its own stack. A cycle is one error, naming at most 10 relations. PG7, PE10. | `the_longest_chain_of_computed_subjectsets_is_accepted`, `the_largest_set_of_relations_reaching_each_other_is_one_cycle`, `a_cycle_error_names_at_most_ten_relations` |
| Many errors | At most 50 are given, then one that says there were more. PG7, PE11. | `errors_stop_at_fifty`, `errors_past_the_limit_keep_the_earliest_in_document_order`, `a_comment_full_of_refused_characters_stops_at_the_limit` |
| Many warnings | At most 50 are given, then one that says there were more. PG7, PE13. | `warnings_stop_at_fifty`, `the_warnings_kept_are_the_first_in_the_document` |
| A huge name, quoted in many messages | A quote is at most 64 bytes. PG7. | `a_huge_malformed_relation_name_is_quoted_cut_in_every_problem`, `a_huge_failed_theory_name_is_quoted_cut_in_every_name_under_it` |
| Text built to make work quadratic | PG7. Sets and maps use the standard library's seeded hasher. | `a_long_relation_name_with_many_undeclared_references_is_refused_in_linear_time`, `many_lists_left_open_are_read_in_linear_time`. [#9](https://github.com/dzong-labs/sungma-lang/issues/9) is for benchmarks. |
| Wide unions, many relations | Nothing limits them apart from the length (PA1). A count over 4,294,967,295 is refused: CG4, CE9. | `there_is_no_cap_on_relations_or_rewrite_length`, `a_union_of_a_million_operands_compiles`, `the_largest_count_is_the_largest_word` |
| Text that panics the parser | PG1. `unsafe` is forbidden, and lints deny `unwrap`, `expect`, `panic!` and indexing. Where indexing is expected, its reason stands beside it. | `any_text_is_parsed_or_refused`, `any_near_tdl_text_is_parsed_or_refused`, the [`tdl` fuzz target](../../fuzz/fuzz_targets/tdl.rs) |

The limits on errors and warnings are on what is given back. While it reads, the parser holds what it has found, which grows with the document, as PG7 allows. A limit on length is chosen with that in mind. Without enough memory the process stops (PA3, CA4). The fuzz target runs on inputs of at most 65,536 bytes; larger ones are met by the tests named here.

### A document read wrongly

| Threat | What stops it | Shown by |
| --- | --- | --- |
| Operators grouped against the grammar | PG2, PE1, PE2 | `every_valid_form_parses_to_its_tree_and_prints_canonically`, with the trees written by hand in [`tests/grammar`](../../tests/grammar/mod.rs) |
| A rule cut short, or read as two | PG2, PG3, PE3, PE4, PE7 | `every_invalid_form_is_refused_where_it_goes_wrong`, `a_relation_inside_a_rewrite_ends_it`, `a_rewrite_left_open_doesnt_swallow_what_comes_next`, `one_bad_namespace_refuses_the_document` |
| A name that looks like another by its letters | Names are ASCII. PG2, PE5. | `names_follow_the_grammar`, `what_isnt_in_the_grammar_is_refused` |
| Two headers or constraints that look alike and aren't | PG2, PE6 | `the_theory_prefixes_every_name_in_headers_and_constraints`, `dots_before_a_constraint_name_it_outside_the_theory`, `a_namespace_declared_twice_is_refused` |
| A comment that shows as a rule, or hides one: a lone CR, a line or paragraph separator, a control character, a text direction character | The document is refused. PG2, PE8. | `a_comment_refuses_controls_separators_and_text_direction`, `a_comment_cant_show_as_another_rule`, `a_carriage_return_cant_write_a_comment_over_a_rule`, `a_carriage_return_without_a_line_feed_is_refused` |
| A character outside comments that doesn't show, such as a byte-order mark or another space | The document is refused. PG2. | `a_byte_order_mark_is_refused`, `what_isnt_in_the_grammar_is_refused` |
| Stored text that differs from what was accepted | PG4, PG5 | `printed_namespaces_parse_back_equal`, `rewrite_text_parses_prints_and_parses_alike`, the `tdl` fuzz target |

The parser is shown by tests and fuzzing, not by proof, and PG2 rests on the specification being right (PA5) and on the text being what its author sent (PA4). A round trip doesn't show PG2; [#53](https://github.com/dzong-labs/sungma-lang/issues/53) asks for a second reader of generated text.

A document can be read as the grammar says and still not as a person takes it. Nothing in the crate refuses these:

- `!` beside `|` without parentheses: `editor | viewer ! banned` excludes `banned` from `viewer` alone, and the printer drops the parentheses of `(a ! b) | c`. [#18](https://github.com/dzong-labs/sungma-lang/issues/18).
- Names that differ only by case. [#21](https://github.com/dzong-labs/sungma-lang/issues/21).
- A factset that has no facts to follow, so `this ! (blocked, member)` can exclude nobody. [#19](https://github.com/dzong-labs/sungma-lang/issues/19).
- A constraint or `theory:` line that means something else than intended. [#22](https://github.com/dzong-labs/sungma-lang/issues/22), [#23](https://github.com/dzong-labs/sungma-lang/issues/23).
- A comment with look-alike letters, right-to-left letters or invisible characters. The printed form has no comments, so reviewing it is safer than reviewing the text as sent.

`parse_one` leaves out the warnings. A caller that wants them uses `parse`.

### Error and warning text

PG8 covers it. A quote is at most 64 bytes, and escapes control and invisible characters and those that set text direction, so a name can't add a line to a log or recolor a terminal (PE12). Every name and character an error or a warning of the parser takes from a document is quoted, as is every name in `NamespaceError` and in a missing or shared id. Tests: `an_error_quotes_a_bounded_and_escaped_cut`, `an_error_escapes_hidden_characters`, `a_problem_quotes_the_names_it_carries`, `a_name_error_quotes_a_bounded_and_escaped_cut_of_the_text`.

A quote escapes right-to-left characters too, so they can't change the order in which a message shows (PG8). Tests: `a_quote_escapes_right_to_left_characters`, `a_quote_shows_left_to_right_characters`, `an_error_escapes_hidden_characters`.

Whoever may see an error or a warning sees part of the document.

## The caller

The caller is trusted, and these are its part:

- **Size.** A document's length is limited at the edge, the service's entry point (PA1), and is not the parser's concern. The compiler takes a rewrite of any size, so a caller that takes one from elsewhere limits it.
- **Resources.** Stack and memory (PA2, PA3, CA4).
- **The text.** It decodes the author's bytes as UTF-8 without changing them (PA4).
- **Who may write.** Parsing says nothing about whether the author may declare a namespace, one under `sungma` included.
- **Trees built in code.** `Namespace::new` refuses a tree deeper than the limit, without a crash, and `compile` and `print` use no more call stack for a deeper one (CG7, PG6). Cloning, comparing, mapping or listing the names of a `Rewrite` recurses to its full depth, so a caller does none of these to a deeper tree. `Namespace::new` doesn't run the checks of a namespace's references to itself; the parser does.
- **Names made unchecked.** `new_unchecked`, the `Display` of names, constraints and references, and `print` neither check nor escape. They are for names that were checked on the way in, such as from storage.

Tests: `a_very_deep_tree_built_in_code_is_refused_without_a_crash`, `a_rewrite_a_million_deep_prints_without_a_crash`, `the_printer_prints_what_no_document_declares`, and CE8.

## The id lookup

`map_to_ids` asks the caller's `Identifiers` for every distinct name of a namespace in one call, the namespace's own included.

| Threat | What stops it | Shown by |
| --- | --- | --- |
| A name left out | The mapping is refused. PG10. | `a_missing_name_is_refused` |
| Two names of one namespace given one id | The mapping is refused, a relation and a namespace included. PG10, CA2 within a namespace, CE11. | `two_names_with_one_id_are_refused`, `mapping_two_namespaces_alike_is_refused` |
| Ids paired with names by their order | The table is keyed by name. Entries not asked for are ignored. | `every_distinct_name_is_asked_for_in_one_call`, `entries_not_asked_for_are_ignored` |
| Two names given one id across namespaces | Nothing in the crate. CA2 is trusted. | |
| A name whose id changes, or differs between namespaces or calls | Nothing in the crate. CA1 is trusted. | |
| An id that is wrong but shared with no name of the namespace | Nothing in the crate. CA1, CA2 and CA5 are trusted. | |
| A lookup that fails or never returns | Its error is given to the caller as it is, neither cut nor escaped. The crate sets no time limit. | `the_error_of_the_lookup_reaches_the_caller` |

The lookup is asked only for a namespace the caller chose to map, so a caller can refuse a document before any id is created for it. How many ids an author may create is the lookup's and Write's to limit.

## The bytecode

| Threat | What stops it | Shown by |
| --- | --- | --- |
| The mapping changes a rewrite | PG10, which gives what CA5 assumes. | `the_tree_keeps_its_order_rewrites_and_constraints` |
| The bytecode means something else than the rewrite | CG1 and CG2, proved of a model: `cg1`, `cg2` in [`Guarantees.lean`](../../proofs/SungmaLang/Guarantees.lean). CE2, CE3, CE4, CE6, CE10, CE12. | `any_rewrite_compiles_and_reads_back` |
| The code differs from the proved model | [The comparison](../../proofs/README.md#the-rust-compiler-against-it) of the two on the edge cases and random trees. | [`scripts/compare.sh`](../../scripts/compare.sh), in CI and weekly |
| Bytecode that isn't one whole rewrite, or has a wrong count | CG3, CG4 (`cg3`, `cg4`) | `the_largest_count_is_the_largest_word`, the random trees |
| Integers stored in another byte order | CG5 (`cg5`), CE7 | `every_example_of_the_bytecode_document_compiles_to_its_words_and_bytes` |
| A deep rewrite overflows the stack | CG7 (`cg7_space`), CE8 | [`tests/compiler_large.rs`](../../tests/compiler_large.rs) |
| Stored bytecode changes its meaning, or is changed | CA3, for the format. The bytecode isn't signed; the store keeps others from writing it. | |

The comparison shows agreement on the trees it runs, not on every tree. [The format](https://github.com/dzong-labs/sungma-check/blob/main/docs/specs/bytecode.md) is Check's.

## Dependencies and the build

The crate has one direct dependency, `thiserror`, whose macro runs while the crate is compiled. `proptest` and `libfuzzer-sys` are for tests and fuzzing only.

| Threat | What stops it |
| --- | --- |
| A crate from somewhere else, or a changed one | `cargo deny` allows crates.io only, `Cargo.lock` pins each version and checksum, and CI builds with `--locked`. |
| A dependency with a reported flaw | `cargo audit` on changes to Rust code or its build settings, for the crate and the fuzz crate, and Dependabot's alerts. |
| A dependency that runs code in the release job | Nothing: packaging compiles the dependencies in the job that can sign. [#70](https://github.com/dzong-labs/sungma-lang/issues/70). |
| A changed action | Each is pinned to a commit, which changes only by a pull request. |
| A change that skips the checks | `main` takes changes through a pull request with the required checks. |
| A release that isn't built from `main`, or is changed later | Only admins push a `v*` tag, the workflow refuses a commit off `main` and a tag that has a release, and each file is attested, as [releases](releases.md) says. |

Dependabot's patch and minor updates merge by themselves once the required checks pass. This is an accepted choice. An update to a crate runs formatting, lints, the docs build, the tests in both profiles, coverage, `cargo audit`, `cargo deny`, fuzzing, the comparison with the model, CodeQL and the proofs. An update to an action runs CodeQL and the proofs, and the Rust checks only when it changes their workflow or a local action. None of these is a review of the new code.

The release uses the stable toolchain of the day. A caller builds with its own lock file, so what it compiles with Sungma-lang is its own to check.

## Out of scope

| What | Owner |
| --- | --- |
| The length of a document (PA1) | The edge, the service's entry point |
| Who may write a namespace, and `sungma`'s protection | Write |
| Constraints, enforced when a fact is stored | Write |
| One name, one id, for good (CA1, CA2) | Write, which implements the lookup: [sungma-write#7](https://github.com/dzong-labs/sungma-write/issues/7) |
| That a relation or namespace named in another namespace exists, and what trusting it means | Whoever resolves references; [Sungma#252](https://github.com/dzong-labs/Sungma/issues/252) |
| Cycles through facts, an exclusion whose excluded side is empty because of the facts, and the bytecode format | Check; [Sungma#249](https://github.com/dzong-labs/Sungma/issues/249) |
| Keeping stored bytecode and names from being changed | The store |
| Flaws in GitHub, Rust or a dependency used as documented | Their own projects, as [SECURITY.md](../../SECURITY.md#scope) says |
