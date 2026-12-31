#!/usr/bin/env python3
"""Check that the differential test notices bugs.

Puts one bug at a time into a temporary copy of Bitcoin Core or rust-bitcoin, rebuilds the harness
from the copy and runs `differential.py`, which has to fail. The checkouts are only read.
"""

import argparse
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
TX_H, SERIALIZE_H, TX_CHECK = "src/primitives/transaction.h", "src/serialize.h", "src/consensus/tx_check.cpp"
TX_RS, CS_RS = "primitives/src/transaction.rs", "consensus_encoding/src/compact_size.rs"

# (what the bug does, codebase, file, old text, new text)
FAULTS = [
    ("none, so this one must pass", "core", TX_H, "", ""),
    ("accept a witness that is empty for every input", "core", TX_H, "if (!tx.HasWitness()) {", "if (false) {"),
    ("ignore unknown flags", "core", TX_H, "if (flags) {\n        /* Unknown", "if (false) {\n        /* Unknown"),
    ("treat every flag as SegWit", "core", TX_H, "if ((flags & 1) && fAllowWitness) {", "if (flags && fAllowWitness) { flags = 1;"),
    ("allow one input too many", "core", TX_H, "num_inputs > MAX_INPUTS_PER_BLOCK", "num_inputs > MAX_INPUTS_PER_BLOCK + 1"),
    ("allow one output too many", "core", TX_H, "num_outputs > MAX_OUTPUTS_PER_BLOCK", "num_outputs > MAX_OUTPUTS_PER_BLOCK + 1"),
    ("read an output count after a zero flag", "core", TX_H, "(num_inputs == 0 && fAllowWitness && flags == 0)", "(false)"),
    ("accept no outputs from peers", "core", TX_H, "num_outputs == 0 && params.reject_empty", "false"),
    ("accept 252 in three bytes", "core", SERIALIZE_H, "nSizeRet < 253", "nSizeRet < 252"),
    ("accept 65535 in five bytes", "core", SERIALIZE_H, "nSizeRet < 0x10000u", "nSizeRet < 0xffffu"),
    ("accept duplicate inputs", "core", TX_CHECK, "if (!vInOutPoints.insert(txin.prevout).second)", "if (vInOutPoints.insert(txin.prevout), false)"),
    ("accept any nonzero flag", "rust", TX_RS, "if segwit_flag != 1 {", "if segwit_flag == 0 {"),
    ("accept a witness that is empty for every input", "rust", TX_RS, "inputs.iter().all(|input| input.witness.is_empty())", "inputs.iter().all(|_| false)"),
    ("reject a transaction that fills a block", "rust", TX_RS, "if weight > MAX_BLOCK_WEIGHT {", "if weight >= MAX_BLOCK_WEIGHT {"),
    ("accept a null prevout with two inputs", "rust", TX_RS, "if tx.inputs.len() > 1 {", "if tx.inputs.len() > 2 {"),
    ("accept 65535 in five bytes", "rust", CS_RS, "if x < 0x10000 {", "if x < 0xFFFF {"),
    ("forget the part of a length in earlier chunks", "rust", CS_RS, "bytes.len().min(len - buf.len())", "bytes.len().min(len - 1)"),
]


def inject(root, file, old, new):
    path = root / file
    if old:
        path.write_text(path.read_text().replace(old, new))


def attempt(args, number, fault):
    what, codebase, file, old, new = fault
    work = Path(args.work, str(number))
    harness = {"core": args.core_harness, "rust": args.rust_harness}
    if codebase == "core":
        shutil.copytree(args.core_dir / "src", work / "src", ignore=shutil.ignore_patterns("test", "qt", "wallet", "leveldb"))
        inject(work, file, old, new)
        build = [HERE / "core/build.sh", work, work / "out"]
        harness["core"] = work / "out/core-harness"
    else:
        # The manifest of the harness finds rust-bitcoin next to the project.
        shutil.copytree(args.rust_dir, work / "rust-bitcoin", ignore=shutil.ignore_patterns("target", ".git"))
        shutil.copytree(HERE / "rust", work / "project/harness/rust", ignore=shutil.ignore_patterns("target"))
        inject(work / "rust-bitcoin", file, old, new)
        build = ["cargo", "build", "--release", "--manifest-path", work / "project/harness/rust/Cargo.toml", "--target-dir", work / "out"]
        harness["rust"] = work / "out/release/rust-harness"
    built = subprocess.run(build, capture_output=True, text=True)
    if built.returncode:
        return "BUILD FAILED", built.stderr[-2000:]

    command = [sys.executable, "-B", HERE / "differential.py", "--quick", "--core-dir", args.core_dir, "--rust-dir", args.rust_dir]
    command += ["--core-harness", harness["core"], "--rust-harness", harness["rust"], "--oracle", args.oracle]
    test = subprocess.run(command, capture_output=True, text=True)
    summary = next((line.strip() for line in test.stdout.splitlines() if "failures" in line), "")
    if not summary:
        summary = "a harness crashed" if "CalledProcessError" in test.stderr else test.stderr[-2000:]
    return ("passed" if test.returncode == 0 else "caught"), summary


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("core-dir", "rust-dir", "core-harness", "rust-harness", "oracle"):
        parser.add_argument(f"--{name}", type=lambda p: Path(p).resolve(), required=True)
    parser.add_argument("--only", choices=("core", "rust"))
    args = parser.parse_args()

    faults = [fault for fault in FAULTS if args.only in (None, fault[1])]
    for _, codebase, file, old, _ in faults:
        found = ((args.core_dir if codebase == "core" else args.rust_dir) / file).read_text().count(old)
        assert not old or found == 1, f"{old!r} occurs {found} times in {file}"

    bad = 0
    with tempfile.TemporaryDirectory() as args.work, ThreadPoolExecutor(4) as pool:
        results = pool.map(lambda pair: attempt(args, *pair), enumerate(faults))
        for (what, codebase, *_, new), (outcome, detail) in zip(faults, results):
            bad += outcome != ("caught" if new else "passed")
            print(f"{outcome:7} {codebase}: {what} ({detail})", flush=True)
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
