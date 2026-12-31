#!/usr/bin/env bash
# Runs every check: verify.sh <bitcoin-dir> <rust-bitcoin-dir>
#
# Needs elan (Lean), a C++20 compiler, cargo and Python 3.10. Set ESBMC to the path of esbmc 9 to run
# that proof too, and FAULTS=1 to also check that injected bugs are noticed.
set -euo pipefail
core=$(cd "$1" && pwd)
rust=$(cd "$2" && pwd)
cd "$(dirname "$0")"
if [ "$rust" != "$(cd ../rust-bitcoin 2>/dev/null && pwd)" ]; then
    echo "harness/rust/Cargo.toml expects rust-bitcoin next to this directory" >&2
    exit 1
fi
mkdir -p build

pids=()
(cd lean && lake build > ../build/lean.log 2>&1 || { cat ../build/lean.log; exit 1; }) & pids+=($!)
harness/core/build.sh "$core" build/core & pids+=($!)
cargo build -q --release --manifest-path harness/rust/Cargo.toml --target-dir build/rust & pids+=($!)
for pid in "${pids[@]}"; do wait "$pid"; done

echo "== Lean: axioms behind the theorems"
(cd lean && lake env lean Audit.lean) | tee build/axioms.log
if grep -v -e 'does not depend on any axioms$' -e '\[propext, Classical.choice, Quot.sound\]$' build/axioms.log; then
    echo "unexpected axiom" >&2
    exit 1
fi

echo "== Bitcoin Core: every CompactSize of 1, 3 and 5 bytes"
build/core/compact-size-exhaustive

if [ -n "${ESBMC:-}" ]; then
    echo "== Bitcoin Core: ReadCompactSize and WriteCompactSize in ESBMC"
    python3 -B harness/core/esbmc.py "$core" "$ESBMC"
fi

echo "== Test vectors of the BIP"
python3 -B bip/bip-XXXX/reference.py

paths=(--core-dir "$core" --rust-dir "$rust" --core-harness build/core/core-harness
    --rust-harness build/rust/release/rust-harness --oracle lean/.lake/build/bin/oracle)
echo "== Bitcoin Core, rust-bitcoin, the models and the reference implementation compared"
python3 -B harness/differential.py "${paths[@]}"

if [ -n "${FAULTS:-}" ]; then
    echo "== Injected bugs"
    python3 -B harness/fault_injection.py "${paths[@]}"
fi
