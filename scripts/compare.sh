#!/usr/bin/env bash
set -euo pipefail

seed="${1:-1}"
count="${2:-100000}"
cd "$(dirname "$0")/.."
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

echo "seed $seed, $count cases"
cargo run --release --locked --quiet --example lean-cases -- "$seed" "$count" "$work/cases"

cases="$(cygpath -w "$work/cases" 2> /dev/null || echo "$work/cases")"
cd proofs
lake build --wfail compare
if ! lake exe compare "$cases" "$count"; then
  echo "To run the Rust on these cases again: scripts/compare.sh $seed $count" >&2
  exit 1
fi
