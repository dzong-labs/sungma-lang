# Sungma-lang

<!-- Once Sungma-lang registers on bestpractices.dev, its badge goes here:
[![OpenSSF Best Practices](https://www.bestpractices.dev/projects/<id>/badge)](https://www.bestpractices.dev/projects/<id>)
-->
[![OpenSSF Scorecard](https://api.scorecard.dev/projects/github.com/dzong-labs/sungma-lang/badge)](https://scorecard.dev/viewer/?uri=github.com/dzong-labs/sungma-lang)

Sungma-lang is TDL, Theory Definition Language, which declares [Sungma](https://github.com/dzong-labs/Sungma)'s namespaces: their relations, the rewrite that computes each one, and the kinds of subject its facts may bind. The crate parses a document, checks each namespace, prints namespaces back, and compiles a rewrite to the bytecode that [sungma-check](https://github.com/dzong-labs/sungma-check) evaluates. [The TDL specification](docs/specs/theory-documents.md) describes the language, [the parser's guarantees](docs/parser-assume-guarantee.md) say what its reading and printing promise, and [the compiler's guarantees](docs/compiler-assume-guarantee.md) say what its bytecode promises. [The threat model](docs/notes/threat-model.md) says what each input may control. [The proofs](proofs/README.md) show this of a model of the compiler, and tests compare the compiler with the model.

```tdl
theory: drive

namespace: folder
  owner<@identity>
  parent<folder>
  viewer: owner | (parent, viewer)

namespace: file
  owner<@identity>
  parent<folder>
  editor<@identity, ..group#member>: this | owner
  viewer: editor | (parent, viewer)
```

[ROADMAP.md](ROADMAP.md) lists what's planned. To report a bug or propose a change, see [CONTRIBUTING.md](CONTRIBUTING.md); to report a vulnerability, see [SECURITY.md](SECURITY.md). Sungma-lang is licensed under [Apache-2.0](LICENSE).

[ARCHITECTURE.md](ARCHITECTURE.md) describes how the parts fit together. [ACCESSIBILITY.md](ACCESSIBILITY.md) says what Sungma-lang commits to for people using assistive technology, and how to report a barrier. Release notes are on [GitHub Releases](https://github.com/dzong-labs/sungma-lang/releases), and in [CHANGELOG.md](CHANGELOG.md) for 0.1.0.

## Development

[CONTRIBUTING.md](CONTRIBUTING.md) says how to build and test Sungma-lang, and what a pull request needs. [docs/notes/releases.md](docs/notes/releases.md) says how a release is cut, built and signed.
