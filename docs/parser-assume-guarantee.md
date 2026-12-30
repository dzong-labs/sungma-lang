---
title: Parser and printer assume-guarantee
type: note
summary: What the parser and printer of TDL, and the mapping from names to ids, owe whoever uses the namespaces, what they may assume, and the edge cases that test each statement.
status: evolving
---

# Parser and printer assume-guarantee

The parser turns a TDL document into namespaces, and the printer turns namespaces into a document. A mapping then replaces a namespace's names with ids. This says what each must give, and what that rests on. A document that is accepted and read wrong can let somebody in, and nothing after the parser can notice.

[The TDL specification](specs/theory-documents.md) owns the language: its grammar, its names, its checks and its limits. None of them is repeated here.

A stage's guarantees are what the next stage assumes. The parser gives namespaces in names, a mapping replaces the names with ids, and [the compiler](compiler-assume-guarantee.md) takes the rewrites from there.

## Model

A *document* is text, a list of Unicode characters of any length.

`parse d` is one of two things:

- *accepted*: one or more namespaces, each with its full name, and a list of warnings;
- *refused*: one or more errors, and no namespaces.

A *namespace* is its relations, each with a rewrite and a set of constraints. Two namespaces are *equal* when they have the same full name and the same relations, with the same rewrites and the same constraints. The order of relations and of constraints doesn't count. The order of operands in a rewrite does.

`print n` is the document for the namespaces `n`.

## Guarantees

PG stands for parser guarantee, PA for parser assumption and PE for parser edge case. The printer's and the mapping's are among them.

PG1. **An answer for every text.** Every document is accepted or refused. None crashes the parser or keeps it from ending.

PG2. **Read as written.** A document is accepted only if it fits the grammar and passes every check the specification lists. Its namespaces are then the ones it spells: every relation, constraint and operator, with each rewrite nested as the grammar nests it, each constraint on its own relation, and each name in full. Nothing is guessed, repaired or left out, comments aside.

PG3. **All or nothing.** A refused document gives no namespaces, not even those that have nothing wrong with them. A warning never refuses one.

PG4. **Round trip.** Accepted namespaces print as a document that parses to equal namespaces.

PG5. **One text.** Accepted namespaces that are equal print as the same document, whatever order they come in.

PG6. **The printer never refuses.** It prints whatever it is given, at any depth and any size, namespaces that no document could declare included. Only for those the parser accepts does PG4 say what the text means.

PG7. **In line with the length.** Parsing takes time and memory in line with the document's length, and printing with the size of the namespaces, apart from sorting. The parser's use of the call stack is limited by the depth limit, and the printer's doesn't grow with depth. The numbers of errors and of warnings are each held to a limit, with one more that says there were more. Every quote in an error or a warning has a limit too. An error for a cycle quotes a limited number of relations, and says how many it leaves out.

PG8. **Honest errors.** An error quotes only what the document holds, with a full name completed by its theory's. It gives the line and column where there is one. Errors come in the order of the document. A quote shows control characters, and those that are invisible or reorder text, as escapes.

PG9. **The same every time.** One version always gives a document the same answer.

PG10. **Mapped as written.** Mapping a namespace from names to ids asks the lookup, in one call, for every distinct name in it, its own included. It gives the namespace in ids, with its own id, only when the lookup gives an id for each of those names and no two of them share one. Each name is then replaced by that id and nothing else changes: the same relations and constraints in the same order, and each rewrite with the same operators, operands and nesting. When the lookup fails, leaves a name out or gives two names one id, there is an error and no namespace. Ids for names that weren't asked for are ignored. That an id is the right one for its name is the lookup's part, as the compiler's CA1 and CA2 say.

## Assumptions

PA1. **Somebody limits the length.** PG7 keeps the cost in line with the length, and the length itself has no limit here. Whoever takes a document from outside refuses one that is too long. Trusted.

PA2. **Enough stack.** The thread has room for the depth limit. 2 MiB is enough. Trusted.

PA3. **Enough memory.** Without it the process stops, and gives no namespaces. Trusted.

PA4. **The text is the document.** The characters are the ones its author sent, decoded from UTF-8 by whoever read the bytes. Trusted.

PA5. **The specification is right.** PG2 is about the grammar and the checks as they are written there. Trusted.

## What rests on this

| Who | Needs | Given by |
| --- | --- | --- |
| The compiler, CA5 | The rewrite as its author wrote it | PG2, and PG10 for the ids |
| Whoever stores a namespace | Nothing from a refused document | PG3 |
| Whoever resolves references | Each namespace already checked against itself, and every name in full | PG2 |
| Whoever shows a stored namespace for editing | That saving it unchanged changes nothing | PG4, PG5 |

## How each is shown

By tests and fuzzing, not by proof. Proving a parser costs far more than proving the compiler, whose input is already a tree.

| Statement | Tests |
| --- | --- |
| PG1 | Random text, random text made from TDL's own words and symbols, and a fuzz target. Also PE9 and PE10. |
| PG2 | Forms of the grammar with their trees written by hand, and forms that must be refused with the place they go wrong. One or more documents for each check. PE1 to PE8. |
| PG3 | A document with one bad namespace among good ones, PE7. |
| PG4 | Generated namespaces, deep and wide, under no theory, one and several, printed and parsed back. The random text and the fuzz target do the same with whatever is accepted. |
| PG5 | The same runs print again and compare the text. Fixed documents show the order. |
| PG6 | Namespaces built in code that no document could declare, and a rewrite a million deep. |
| PG7 | Documents large enough that quadratic work would show, and PE9 on a 2 MiB stack. |
| PG8 | Each kind of error with its place and its whole message, after characters of several bytes too. PE11 and PE12. |
| PG9 | The parser reads nothing but the text. |
| PG10 | A fixed document mapped with a fixed table: `every_distinct_name_is_asked_for_in_one_call`; `the_tree_keeps_its_order_rewrites_and_constraints`, over a union, an exclusion, a fact-to-subjectset and every kind of constraint; `a_missing_name_is_refused`; `two_names_with_one_id_are_refused`; `the_error_of_the_lookup_reaches_the_caller`; `entries_not_asked_for_are_ignored`. |

The round trip doesn't show PG2. A parser and a printer that share a mistake agree with each other. That is why the trees of the forms are written by hand.

## Edge cases

PE1. **Precedence.** `a | b & c` is `a | (b & c)`, and `a ! b & c` is `(a ! b) & c`. Read as `a ! (b & c)`, the second would let in whoever is in `a` and `b` and not in `c`. Tests PG2.

PE2. **Exclusions in a row.** `a ! b ! c` is `(a ! b) ! c`. Read as `a ! (b ! c)`, it would let in whoever is in all three. Tests PG2.

PE3. **An exclusion cut short.** `viewer: editor !` with nothing after it is refused. It is never read as `editor`. Tests PG2.

PE4. **An exclusion before a relation.** In `viewer: editor ! banned: this`, `banned` starts the next relation, so the rewrite of `viewer` ends at `!`, and the document is refused. Tests PG2.

PE5. **Letters that look alike.** A name with a letter outside the grammar is refused, whether it is `é` or a Cyrillic `е`. So a name can't pass for another by using one. `This` is refused as a relation's name, so it can't pass for `this`. Tests PG2.

PE6. **The theory's name.** Under `theory: drive`, `<folder>` is `drive.folder` and `<..folder>` is `folder`. They bind different subjects. Two headers that spell one full name, as `t.a` and, under `theory: t`, `a`, are one namespace declared twice, and refused. Tests PG2.

PE7. **One bad namespace.** A good namespace, and one whose rewrite names a relation it doesn't declare. The document is refused, and the good one isn't given. Tests PG3.

PE8. **A comment.** A comment runs to the line feed. In `editor // the usual ! banned`, the exclusion is part of the comment, and the rewrite is `editor`. A comment can't hold a control character other than a tab or the CR of the CRLF that ends it, a line or paragraph separator, or a character that sets text direction. So a CR or U+2028 before the `!` can't make an editor show the exclusion as a line of its own, and U+202E can't reorder it. The document is refused. Outside comments, a CR without an LF after it is refused too, so one before a `//` can't make a terminal write the comment over the rule. Tests PG2.

PE9. **Deep nesting.** A rewrite as deep as the limit is accepted, and one a level deeper is refused. So is one inside 200,000 parentheses, on a call stack of 2 MiB. Tests PG1, PG7.

PE10. **A long chain and a large cycle.** 100,000 relations, each computed from the next, are accepted. A large set of relations that all reach each other is refused as one cycle, with a short error. Tests PG1, PG7.

PE11. **More errors than the error limit.** The first ones in the document are given, then one that says there were more. Tests PG7, PG8.

PE12. **A name that would forge a log.** A malformed name that holds a line feed can't be quoted, since a line feed ends it. One that holds a U+202E or another control character is quoted with escapes, and one of 100,000 characters is cut. Tests PG8.

PE13. **More warnings than the warning limit.** The first ones in the document are given, then one that says there were more. Tests PG7.

## Non-guarantees

- That a namespace or relation a constraint names in another namespace exists. Whoever resolves references checks that, since the parser reads one namespace at a time.
- That a computed subjectset is declared in the namespaces a factset's facts lead to. A rewrite names only relations, so nothing says which namespaces those are until Check reads the facts. Where it isn't declared, its closure is empty. In `editor ! (parent, baned)`, with `banned` misspelled, nobody is excluded.
- That a rewrite is what its author meant. Warnings help with that, and refuse nothing.
- That a document looks to a person the way the parser reads it. A comment can hold letters that look like others, right-to-left letters, which an editor may show in another order than they're written, and invisible characters such as a zero-width joiner.
- That a namespace may be written by whoever sent it, one whose first segment is `sungma` included. Write decides that.
- That comments, line breaks and the author's order survive a round trip.
- That the tree of a namespace built in code is safe to copy or compare at any depth. The parser never gives one deeper than the limit.

## Security

Whoever sends a document chooses all of it, so it is untrusted: its length, its nesting, its names and its characters. PG1 and PG7 keep it from crashing the parser or costing more than its length. PG8 keeps its text from forging a log line or a terminal's output.

The parser is trusted by everything after it. A rewrite read wrong is a rule like any other, and the compiler's proof carries it faithfully into the bytecode. PG2 is the guarantee that keeps a wrong grant out, and PE1 to PE4 and PE6 are where a small mistake would make one.

A person who reviews a document trusts what an editor shows. The printed form has no comments and no characters outside the grammar, so it shows what the parser read. Reviewing that is safer than reviewing the text as sent.

The parser keeps no secrets. An error or a warning can quote the document, so whoever may see one sees part of it.

## Choices

### Proof or tests

**Chosen:** tests and fuzzing.

| Option | For | Against |
| --- | --- | --- |
| Prove it | PG2 for every document. | Text, places, recovery after an error and every check would need a model, and the model would be compared with the code by tests anyway. |
| **Test it** | It runs the code itself. | A mistake that no form, generated document or fuzzed text meets stays hidden. |

**Reconsider if** a wrong reading ever gets past the tests. See [#53](https://github.com/dzong-labs/sungma-lang/issues/53) for a second reader in the tests.

### Whether a document with an error gives its good namespaces (PG3)

**Chosen:** it gives none.

| Option | For | Against |
| --- | --- | --- |
| Give the good ones | One mistake doesn't hold up the rest. | A caller could store part of what the author sent and take it for the whole. |
| **Give none** | What is stored is what was sent. | The author fixes every error first. |

### Whether the parser limits a document's length

**Chosen:** it doesn't.

| Option | For | Against |
| --- | --- | --- |
| Limit it | No caller can forget to. | A document already stored could become unreadable when the limit changes. |
| **Leave it to the caller** | What was stored is always read back. | Each place that takes a document from outside needs its own limit. |
