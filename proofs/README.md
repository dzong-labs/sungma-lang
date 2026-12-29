# Proofs

A Lean 4 model of the compiler and of [the bytecode format](https://github.com/dzong-labs/sungma-check/blob/main/docs/bytecode.md), and proofs of the guarantees of [the assume-guarantee note](../docs/compiler-assume-guarantee.md). The proofs are about the model, not the Rust code. [A comparison](#the-rust-compiler-against-it) runs both.

| File | Holds |
|------|-------|
| `Model.lean` | The rewrite tree and its size. `Spells words tree`, the format, written from its EBNF and not from the compiler. `Fits`, that every count fits. `Meaning`, a meaning built operator by operator, and `Meaning.of`, what it gives a tree. |
| `Compiler.lean` | `compile`, the decoder `decode`, `Meaning.ofWords`, which gives bytecode its meaning by the opcode table as it reads the words, and `bytes` and `wordsOf`. |
| `Machine.lean` | The compiler as a loop over a stack of its own, one step at a time, and its proofs. |
| `Lemmas.lean` | What the guarantees are proved from. |
| `Guarantees.lean` | The guarantees. |
| `Cases.lean` | The edge cases that can be computed, and the examples of the bytecode document. |

## Guarantees

| Guarantee | Theorems | Says |
|-----------|----------|------|
| CG1 | `cg1`, `cg1_decoder`, `cg1_compiler`, `cg1_one_reading`, `cg1_no_proper_prefix` | Decoding compiled bytecode gives the tree back. The decoder accepts exactly what spells a tree. The compiler gives exactly the list that spells the tree. A list spells one tree at most, and no spelling is a proper prefix of another. |
| CG2 | `cg2`, `cg2_any_list` | Bytecode read by the opcode table means what the tree means. A list that isn't well formed has no meaning. |
| CG3 | `cg3` | Compiled bytecode is one whole rewrite. |
| CG4 | `cg4`, `cg4_list` | `compile` gives nothing exactly when some count doesn't fit, and a list otherwise. |
| CG5 | `cg5`, `cg5_order`, `cg5_only`, `cg5_ragged` | Four bytes for each integer, the most significant first. Reading them back gives the list, and nothing else reads as it. Bytes whose number isn't a multiple of four read as nothing. |
| CG6 | none | `compile` and `bytes` are functions. |
| CG7 | `cg7_length`, `cg7_steps`, `cg7_space` | At most three integers for each node. The machine gives what `compile` gives within two steps for each node. Its stack holds no more items than the tree has nodes. |

## CG2 and Check's model

`cg2` holds for every `Meaning`: any type, with a value for `this`, for computed and for fact-to, and binary union, intersection and exclusion on it. A union of several is grouped from the left, and a union of one is its operand.

To apply it to [Check's model](https://github.com/dzong-labs/sungma-check/blob/main/proofs/SungmaCheck/Model.lean), take the type to be Check's `Rewrite`, and each operation to be its constructor, with a relation's id turned into its name. Then `cg2` says that the bytecode, read by the opcode table, is the very rewrite that Check's model has for the tree. Check's `Holds`, Γ, two bounds, in, out and contradictory are all defined from the rules and facts, so they are the same for both. That holds for one relation's bytecode and for every relation's at once.

The type can't be a set of subjects, or a bound. Check's `Holds` reads the excluded side of a `!` from a guess indexed by the excluded rewrite itself. The bounds of `a ! b` therefore need the rewrite `b`, and not only what `b` means.

This last step is an argument, not a Lean theorem. These proofs don't import Check's.

## The machine

A state is a stack and the integers written so far. An item of the stack is a node to write, or the operands of a union or an intersection still to be written. Each step takes the top item. It writes a node's opcode, ids and count and pushes its operands, or moves on to the next operand. It refuses at the first count that doesn't fit.

The bounds count steps and items. They are bounds on time and memory when a step takes constant time: appending to the list, pushing, and counting a node's operands.

## Assumptions

- CA4, enough memory, is left out. Lists and numbers have no limit in the model.
- The call stack isn't modelled. CG7's claim about it rests on the code keeping its stack as the machine does, and on the test for CE8.
- CA1, CA2 and CA5 are about names, and the model has only ids. CE11 shows what CA2 keeps out.
- CA3 is a promise of the format. `Spells` is the format as it is written.
- `Spells` matches the EBNF by reading it, and nothing checks that.
- Lean's standard axioms, `propext`, `Classical.choice` and `Quot.sound`, and no others.

## The Rust compiler against it

`scripts/compare.sh [seed] [count]` compiles generated trees with the Rust compiler and with `compile` and `bytes`, and fails on any difference. `examples/lean-cases.rs` writes each tree as text of its own, not as bytecode, with the integers and bytes the Rust gives. `Compare.lean` reads it.

The Rust follows [the machine](#the-machine), and the comparison runs the recursive `compile`. That's sound because `cg7_steps` proves that the two give the same result for every tree, a refusal included.

The trees are the examples of the bytecode document, the edge cases and random trees. CE8 is compared at 5,000 deep and wide, since the model's appends take quadratic time on a tree nested in its base. The tests compile it at a million. CE9's tree is too big to build, and the count check is tested on its own.

The run also fails when it compares fewer trees than it was told, or when a kind of node is in fewer than one tree in a thousand.

## Build

Install [elan](https://github.com/leanprover/elan), which installs the Lean version `lean-toolchain` names, then:

```sh
cd proofs
lake build --wfail
```

`--wfail` turns warnings into errors, so a `sorry` fails the build. CI also fails when `SungmaLang.lean` doesn't import a file, since the axiom audit sees only what it imports, then audits each declaration's axioms and fails on any beyond the three above.
