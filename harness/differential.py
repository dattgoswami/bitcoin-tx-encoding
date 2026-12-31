#!/usr/bin/env python3
"""Compare Bitcoin Core, rust-bitcoin and the Lean models on one corpus.

Three things are checked for every input:

1. The Lean model of each decoder predicts exactly what the real one does: whether it accepts, every
   field, and how many bytes are left.
2. The real decoders differ only where the theorems say they do. This is worked out from their
   output alone, without the models.
3. The reference implementation of the BIP decodes what Core decodes from peers, up to the block
   weight limit.
"""

import argparse
import os
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from corpus import corpus, cs

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "bip/bip-XXXX"))
import reference  # noqa: E402

SHARD_BYTES = 6_000_000
SHARD_FRAMES = 4_000


def shards(items):
    shard, size = [], 0
    for item in items:
        if shard and (size + len(item[1]) > SHARD_BYTES or len(shard) == SHARD_FRAMES):
            yield shard
            shard, size = [], 0
        shard.append(item)
        size += len(item[1])
    yield shard


def run(program, frames, count):
    # The models recurse once per input or output, so they need all the stack they can get.
    command = ["/bin/sh", "-c", 'ulimit -s "$(ulimit -H -s)"; exec "$0"', program]
    done = subprocess.run(command, input=frames, stdout=subprocess.PIPE, check=True)
    lines = done.stdout.decode().splitlines()
    assert len(lines) == count, f"{program} printed {len(lines)} lines for {count} inputs"
    return lines


def weight(result):
    """BIP 141 weight of the transaction in a line of output."""
    base, witness, has_witness = 8, 2, False
    counts = {"i": 0, "o": 0}
    for part in result.split(" ")[2:]:
        if part[0] in counts:
            counts[part[0]] += 1
        if part[0] == "i":
            fields, *items = part.split(",")
            script = len(fields.split(":")[2]) // 2
            base += 40 + len(cs(script)) + script
            witness += len(cs(len(items))) + sum(len(cs(len(x) // 2)) + len(x) // 2 for x in items)
            has_witness |= bool(items)
        elif part[0] == "o":
            script = len(part.split(":")[1]) // 2
            base += 8 + len(cs(script)) + script
    base += len(cs(counts["i"])) + len(cs(counts["o"]))
    return 4 * base + (witness if has_witness else 0)


def compare(core, verdict, rust):
    """Name how the two real decoders relate on one input. A name in capitals is a failure."""
    if core == "-" and rust == "-":
        return "both reject"
    if core == "-":
        return "only rust-bitcoin accepts: no inputs" if " i" not in rust else "ONLY RUST-BITCOIN ACCEPTS"
    if rust == "-":
        if verdict == "invalid":
            return "only Core decodes: CheckTransaction rejects it afterwards"
        return "only Core decodes: over the block weight limit" if weight(core) > 4_000_000 else "ONLY CORE ACCEPTS"
    if core != rust:
        return "READ DIFFERENTLY"
    if verdict != "valid" or weight(core) > 4_000_000:
        return "RUST-BITCOIN ACCEPTS AN INVALID TRANSACTION"
    return "both accept, reading the same"


def run_reference(data):
    """Decode with the reference implementation, and print the result like the harnesses do."""
    try:
        tx, end = reference.decode(data)
    except reference.InvalidEncoding:
        return "-"
    assert reference.encode(tx) == data[:end]
    line = f"{len(data) - end} v{tx.version}"
    for i in tx.inputs:
        line += f" i{i.txid.hex()}:{i.vout}:{i.script_sig.hex()}:{i.sequence}"
        line += "".join("," + item.hex() for item in i.witness)
    line += "".join(f" o{o.value % 2**64}:{o.script_pubkey.hex()}" for o in tx.outputs)
    return f"{line} l{tx.lock_time}"


def check(programs, shard):
    frames = b"".join(len(b).to_bytes(4, "little") + b for _, b in shard)
    core, rust, model = (run(p, frames, len(shard)) for p in programs)
    tally, failures = Counter(), []
    for (group, tx), c, r, m in zip(shard, core, rust, model):
        witness, p2p, legacy, verdict = c.split("\t")
        relation = compare(witness, verdict, r)
        tally[group, relation] += 1
        problems = [relation] if relation.isupper() else []
        if "CHUNKING" in r or "NOT-CANONICAL" in c + r:
            problems.append("chunking or canonicity")
        expected = run_reference(tx)
        if p2p != expected and (expected == "-" or weight(expected) <= 4_000_000):
            problems.append(f"reference: {expected[:200]} but Core {p2p[:200]}")
        for name, real, predicted in zip(("witness", "p2p", "legacy", "check", "rust"), [*c.split("\t"), r], m.split("\t")):
            if real != predicted:
                problems.append(f"model of {name}: {predicted[:200]} but really {real[:200]}")
        if problems:
            failures.append((group, tx.hex()[:400], problems))
    return tally, failures


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("core-dir", "rust-dir", "core-harness", "rust-harness", "oracle"):
        parser.add_argument(f"--{name}", type=Path, required=True)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--quick", action="store_true", help="fewer mutants, and not the slowest limits")
    args = parser.parse_args()

    programs = (args.core_harness, args.rust_harness, args.oracle)
    tally, failures = Counter(), []
    with ThreadPoolExecutor(max(1, (os.cpu_count() or 2) // 2)) as pool:
        work = shards(corpus(args.core_dir, args.rust_dir, args.seed, args.quick))
        for t, f in pool.map(lambda s: check(programs, s), work):
            tally += t
            failures += f

    relations = sorted({relation for _, relation in tally})
    for relation in relations:
        counts = {g: n for (g, r), n in sorted(tally.items()) if r == relation}
        print(f"{sum(counts.values()):8}  {relation}  {counts}")
    print(f"{sum(tally.values()):8}  inputs, {len(failures)} failures")
    for group, tx, problems in failures[:20]:
        print(group, tx, *problems, sep="\n    ")
    sys.exit(bool(failures))


if __name__ == "__main__":
    main()
