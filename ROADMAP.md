# Roadmap

What Sungma-lang will build, from the scope the [README](README.md) sets. The items are the plan for the next year, in the order they depend on each other. Done means built, tested and merged. Until something is merged it stays on the list.

1. Threat model for the parser and the compiler: what each input may control, and what the crate guarantees. It changes with the code that handles those inputs.
2. Compiler from a rewrite to the bytecode that sungma-check evaluates: write its guarantees first, then prove them in Lean, then write the code.
3. Release builds: once there is something to ship, the release workflow builds it and signs it alongside the source archive, as [releases](docs/notes/releases.md) describes.

## Not planned

What Sungma-lang will not do, this year or later, is listed here as it's decided.
