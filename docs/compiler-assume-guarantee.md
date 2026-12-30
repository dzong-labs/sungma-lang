---
title: Compiler assume-guarantee
type: note
summary: What the compiler owes whoever stores or evaluates its bytecode, what it may assume, and the edge cases that test each statement.
status: evolving
---

# Compiler assume-guarantee

The compiler turns a rewrite into bytecode for Check. This says what the bytecode must be, and what that rests on. Bytecode that is well formed and wrong can let somebody in, and nothing after the compiler can notice, so its guarantees are proved and not only tested.

`sungma-check` owns the format, in [Bytecode](https://github.com/dzong-labs/sungma-check/blob/main/docs/bytecode.md). What a rewrite means is in the model of [Check's document](https://github.com/dzong-labs/sungma-check/blob/main/docs/check-assume-guarantee.md#model). Neither is repeated here.

## Model

A name reaches the compiler as its *id*, an unsigned 32-bit integer. The compiler sees no names, and reads nothing but what it is given.

A *rewrite* `t` is a tree:

```
t ::= this
    | computed q            q is a relation's id
    | fact-to f q           f is the factset's id, q a relation's
    | union t1 ... tk       k is at least 1
    | intersection t1 ... tk
    | exclusion t1 t2       t1 is the base, t2 the excluded side
```

The operands of a union or an intersection are in order. `a | (b | c)`, `(a | b) | c` and `a | b | c` are three different trees. A union of `t1 ... tk` means `t1 | ... | tk`, grouped from the left, and an intersection the same with `&`. A union or an intersection of one means its operand.

The *size* of a rewrite is its number of nodes: every operator, `this`, computed and fact-to counts as one.

`compile t` is a list of unsigned 32-bit integers, or a *refusal*. `bytes b` is the list `b` laid out as bytes. `decode b` is the tree that `b` spells in the format, when `b` is well formed. The format can be read in one way only, so there is never more than one.

## Guarantees

CG stands for compiler guarantee, CA for compiler assumption and CE for compiler edge case.

CG1. **The same rewrite.** When `compile t` is a list, `decode (compile t) = t`: the same operators, operands and ids, in the same order and nested the same way.

CG2. **The same meaning.** For any facts, and any rewrites for the other relations, the bytecode and the rewrite put the same subjects in, the same out, and leave the same contradictory. Follows from CG1, since the format gives each opcode the meaning of the operator it stands for. With CA1, CA2 and CA5, that is also what the rewrite means as its author wrote it, in names.

CG3. **Well formed.** The bytecode is one whole rewrite, with nothing left over. Follows from CG1.

CG4. **A list or a refusal.** Given CA4, every rewrite compiles, however deep or wide it is, with one exception. A count is one 32-bit integer, so a union or an intersection of more than 4,294,967,295 operands is refused, and so is the whole rewrite that holds it. It is never written with a count that is wrong.

CG5. **Bytes.** `bytes b` holds the integers of `b` in order, four bytes each, the most significant first, and nothing else. Reading them back gives `b`.

CG6. **The same every time.** One version of the compiler always gives the same rewrite the same list and the same bytes.

CG7. **Ends.** The list has at most three integers for each node of the rewrite. Compiling takes time and memory in line with the size, and its use of the call stack doesn't grow with the depth. That covers the compiler alone: whatever builds, copies, compares or frees a deep tree has to see to its own.

## Assumptions

CA1. **A name has one id.** It is the same wherever the name is used, in every namespace, and it never changes, since stored bytecode holds it. The bytecode for `(parent, viewer)` holds one id for `viewer`, and Check looks it up in whichever namespace a fact leads to. If `viewer` had another id there, that fact would lead to nobody. Trusted.

CA2. **An id has one name.** No two names are ever interned with the same id, in one namespace or across them, and an id is never given to another name later. If `editor` and `banned` shared one, `editor ! banned` would leave nobody in. If `viewer` and `owner` shared one, every viewer could pass for an owner. Trusted across namespaces. Within one, mapping the namespace from names to ids refuses two names with the same id.

CA3. **An opcode keeps its meaning.** The format never gives a number another meaning, so bytecode that was stored still means what it did. The bytecode document promises this. CG2 rests on it for bytecode that was stored.

CA4. **Enough memory.** There is room for the list, its bytes and the compiler's working space, and their lengths fit the machine's own integers. Without it the compiler stops, and gives no list. Trusted.

CA5. **The tree is the author's.** It is the rewrite as written, with each name replaced by its id and nothing else changed. [PG10](parser-assume-guarantee.md#guarantees) gives this for a namespace mapped from names to ids. Facts, relations and questions use the same ids. Trusted.

CG2 needs CA1, CA2 and CA5 only for what it says about names. The rest hold for any ids at all. Whoever interns the names answers for CA1 and CA2, and whoever puts the ids in the tree answers for CA5. The compiler can't see any of the three fail.

## What Check rests on this

| Check's readers owe | Given by |
| --- | --- |
| RRG3, the same meaning | CG2 |
| RRG4, well formed | CG3 |

A reader also has to give back the bytecode that was stored, for the relation it was compiled from. That is the store's part, not the compiler's.

## How each is shown

| Statement | Proof | Test |
| --- | --- | --- |
| CG1 | Decoding what the encoder writes gives back the tree. The decoder accepts exactly the lists the format allows, and gives each its one reading. | Random trees, read back by a decoder written for the tests, and the fixed lists of the edge cases |
| CG2 | From CG1 and the two tables of meaning. | |
| CG3 | From CG1. | The same random trees |
| CG4 | The encoder refuses exactly when some count doesn't fit. | CE8, CE9 |
| CG5 | Reading the bytes gives back the integers. | The examples of the bytecode document, and CE7 |
| CG6 | The encoder is a function. | |
| CG7 | The encoder ends, takes a number of steps in line with the size, keeps a stack of its own no longer than the size, and writes at most three integers for each node. | CE8, for the call stack |

The [proof](../proofs/README.md) is of a model of the compiler. That the code does what the model does is shown by tests: the code and the model agree on random trees, and on the edge cases below. CE8 is compared at a smaller size, and tested in the code at its own. CE9 is tested in each on its own.

## Edge cases

Ids are written as numbers, and `viewer` is 4, `editor` 5 and `banned` 9.

CE1. **The examples.** Every example in the bytecode document compiles to the list and the bytes given there. Tests CG1, CG5.

CE2. **Nested unions.** `editor | (banned | viewer)` is `4, 2, 2, 5, 4, 2, 2, 9, 2, 4`, a union of two that holds a union of two. `editor | banned | viewer` is `4, 3, 2, 5, 2, 9, 2, 4`. Tests CG1.

CE3. **The two sides of an exclusion.** `editor ! banned` is `6, 2, 5, 2, 9`, and `banned ! editor` is `6, 2, 9, 2, 5`. Swapped, the first would let in the banned who aren't editors, and nobody else. Tests CG1, CG2.

CE4. **Nested exclusions.** `editor ! banned ! viewer` is `6, 6, 2, 5, 2, 9, 2, 4`, and `editor ! (banned ! viewer)` is `6, 2, 5, 6, 2, 9, 2, 4`. They mean different things. Tests CG1, CG2.

CE5. **A union of one.** A tree built in code can hold one. `editor` alone in one is `4, 1, 2, 5`. Tests CG1, CG3.

CE6. **An id that is also an opcode.** `viewer`, 4, is `2, 4`. The 4 is a name because of where it stands. Tests CG1, CG3.

CE7. **The first and last ids.** 0 and 4,294,967,295 are ids like any other. As bytes, the id 16,909,060 is `01020304`. Tests CG1, CG5.

CE8. **A very deep and a very wide rewrite.** An exclusion nested a million deep, and a union of a million operands. Both compile, on a call stack of ordinary size. Tests CG4, CG7.

CE9. **A count that doesn't fit.** A union of 4,294,967,296 operands is refused. A tree that size is too big to build in a test, so the check of the count is tested on its own. Tests CG4.

CE10. **The same operand twice.** `editor | editor` keeps both. Tests CG1.

CE11. **Two names with one id.** `editor` and `banned` are both 5, in a tree built in code. `editor ! banned` arrives as `5 ! 5` and compiles to `6, 2, 5, 2, 5`. CG1 holds, and the author's rule is lost. Tests CA2.

CE12. **An intersection.** `editor & viewer` is `5, 2, 2, 5, 2, 4`. Tests CG1.

## Non-guarantees

- That a relation the bytecode names exists. One that isn't live has an empty closure.
- That the rewrite passed the checks of a namespace. The compiler takes any tree.
- That the rewrite is what its author meant.
- What a relation's constraints are. Bytecode holds only the rewrite, and constraints are judged before a fact is stored.
- That a cycle is harmless. Check deals with those.
- That the bytecode is the shortest or the fastest with its meaning.

## Security

Whoever writes a namespace chooses the rewrite, so it is untrusted, and so are its size and depth. CG4 and CG7 keep a deep rewrite from using up the call stack, and any rewrite from being written as something else. They don't limit its size: whoever takes a rewrite from outside does that.

The compiler is trusted by everything after it. Bytecode that is well formed and wrong looks like any other, so Check would evaluate it, and give a wrong verdict with nothing to show it. That is why CG1 is proved.

The compiler keeps no secrets, and its bytecode isn't signed. Whoever can change bytecode where it is stored can change a rule. Keeping them out is the store's part, as A7 of Check's document says.

## Choices

### Whether the bytecode keeps the rewrite's shape (CG1)

**Chosen:** it does, exactly.

| Option | For | Against |
| --- | --- | --- |
| **Keep the shape** | One theorem gives the meaning. Bytecode can be read back and compared with its source. | Nested unions cost Check a little more. |
| Change it | Less for Check to do. | Each change needs a proof that it keeps the meaning, through exclusions and cycles too. |

**Reconsider if** the shape of rewrites shows in how long checks take. The format allows it. See [#44](https://github.com/dzong-labs/sungma-lang/issues/44).

### Whether the compiler looks up ids

**Chosen:** it doesn't. It is given a tree that holds them.

| Option | For | Against |
| --- | --- | --- |
| Look them up | One call from names to bytecode. | A lookup can fail and take time, and the proof would have to cover it. |
| **Take ids** | The compiler is a function of a tree, and reads nothing else. | Something before it has to put the ids in. |

### Whether the compiler writes bytes

**Chosen:** it gives the integers, and the bytes too.

| Option | For | Against |
| --- | --- | --- |
| Integers only | Less to write. | Everything that stores or sends them chooses a byte order, and one could choose wrong. |
| **Both** | The order is in one place, and proved. | One more guarantee. |
