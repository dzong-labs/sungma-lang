# Contributing

Thanks for helping with Sungma-lang. Everyone taking part follows the [code of conduct](CODE_OF_CONDUCT.md).

## Reporting a bug or asking for a feature

Open a [GitHub issue](https://github.com/dzong-labs/sungma-lang/issues). For a bug, give the version or commit, what you did, what you expected and what happened.

A question about Sungma-lang, or an idea that isn't a concrete request yet, goes to [GitHub Discussions](https://github.com/dzong-labs/sungma-lang/discussions). Issues are for bugs and for work that is agreed or ready to agree on.

A security flaw goes through [SECURITY.md](SECURITY.md) instead, never a public issue.

## Proposing a change

For anything larger than a small fix, open an issue first so we can agree on the design before you write the code.

Then send a pull request against `main`. Each pull request is squashed into one commit, so its title becomes the commit message. Write it in the imperative and say what changes, as the existing history does: "Describe the project in the README".

## What a pull request needs

CI's `passed` check must succeed. It runs these, and the hooks run most of them locally:

- Formatting: `cargo fmt --all --check`.
- Lints: `cargo clippy --workspace --all-targets --all-features` with warnings denied. The crate forbids `unsafe` and denies `unwrap`, `expect`, `panic!`, indexing and their kin, tests included: failures are values, and tests return `Result` and propagate with `?`.
- Docs: `cargo doc --workspace --no-deps` with warnings denied.
- Tests: `cargo test --workspace`, in the dev and release profiles.
- Coverage: line coverage stays at or above 95%, measured with `cargo llvm-cov`.
- Mutation testing: no mutant of a line the pull request changes survives `cargo mutants`.
- Fuzzing: `scripts/fuzz.sh 30` finds no crash.
- Dependency audit: `cargo audit --deny warnings`, and again with `--file fuzz/Cargo.lock` for the fuzz crate.
- Dependency graph: `cargo deny --locked check bans licenses sources`, under the rules in `deny.toml`.
- CodeQL, for Rust and for the workflows.
- Agreement with the proofs: `scripts/compare.sh`, described below, on a change to the Rust, the proofs or the pipeline.
- Sign-off: every commit is signed off by its author, as [License](#license) describes. The `DCO` check verifies it on every pull request; only Dependabot's own commits, on pull requests it opened, are exempt.

CI's `proofs passed` check must succeed too. It builds the Lean proofs and audits their axioms; [proofs/README.md](proofs/README.md#build) says how to build them locally.

Enable the hooks once per clone:

```sh
git config core.hooksPath .githooks
```

The prepare-commit-msg hook signs off each commit, and the commit-msg hook requires a `Fixes #N` line naming the issue the change implements, or `Fixes N/A` when there is none. The `Issue` check holds each pull request's description to the same rule. The pre-push hook needs `cargo-llvm-cov`, `cargo-audit` and `cargo-deny`.

CI runs on Linux. `scripts/linux.sh` runs a cargo command, such as clippy, the tests or `cargo mutants`, in a Linux container with Podman. Install cargo-mutants into the container's tools volume once, then run it:

```sh
scripts/linux.sh install --locked --root /tools cargo-mutants@27.1.0
scripts/linux.sh mutants --workspace
```

As in CI on a pull request, `mutants` tests only the lines changed since the branch left `origin/main`, committed or not. The build stays in the container and is discarded with it; named volumes keep the toolchain, the cargo registry and the installed tools.

The weekly workflow runs the property tests with many more cases, and checks that the release package is reproducible: `scripts/reproducible.sh` packages the crate twice, from two clones, with `scripts/package.sh`, the packaging the release workflow signs, and compares them bit for bit.

`scripts/compare.sh [seed] [count]` compares the compiler with [the proved model of it](proofs/README.md#the-rust-compiler-against-it). It needs cargo and [elan](https://github.com/leanprover/elan). A seed and count give the same trees every time. CI runs seed 1; the weekly workflow takes a fresh seed, prints it and runs more trees.

`scripts/fuzz.sh` fuzzes every target under `fuzz/fuzz_targets`, on Linux, with a nightly toolchain and `cargo-fuzz`. The Rust workflow runs it for 30 seconds a target, and the Weekly workflow for ten minutes.

```sh
NIGHTLY=nightly-2026-10-01 scripts/fuzz.sh 60
```

## Tests

Tests come with the change, written first where you can. New behaviour gets tests of that behaviour, and a bug fix gets a test that fails without the fix. A pull request that adds functionality without tests won't merge. Tests that a broken parser can make very slow go in `tests/tdl_large.rs`, and those of the compiler in `tests/compiler_large.rs`. `cargo test` runs each after the quick file of the same name and stops at the first file that fails, so mutation tests don't time out on them.

## Code and docs

- A change a user can see updates the [README](README.md). Its pull request title becomes its line in the release notes on [GitHub Releases](https://github.com/dzong-labs/sungma-lang/releases), so write the title for a user. [CHANGELOG.md](CHANGELOG.md) holds the notes for 0.1.0 only.
- No `unsafe`.
- A new dependency, including a crate or a GitHub Action, needs a reason in the pull request. Prefer well-maintained ones with few dependencies of their own. Pin each action to a full commit SHA.
- Never commit a key, a token, a password or other secret, even a test one.
- Cryptography goes through established, published libraries. Don't implement a primitive.

## License

Sungma-lang is licensed under [Apache-2.0](LICENSE). By sending a pull request you agree that your contribution is licensed under the same terms, as section 5 of the license says.

Each commit must be signed off under the [Developer Certificate of Origin](https://developercertificate.org): a `Signed-off-by` line with your name and email certifies that you have the right to submit the change under the project's license. `git commit -s` adds the line, and so does the prepare-commit-msg hook in `.githooks`. A commit without it fails the `DCO` check.
