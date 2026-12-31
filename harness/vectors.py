#!/usr/bin/env python3
"""Write the test vectors of the BIP, after checking them with every implementation.

Every transaction goes through Bitcoin Core, rust-bitcoin, the Lean models and the reference
implementation. The only disagreement allowed is the one the BIP documents: rust-bitcoin's extended
encoding without inputs.
"""

import argparse
import json
import sys
from pathlib import Path

from corpus import LOCK, VERSION, block_transactions, cs, one_input
from differential import run

BIP = Path(__file__).resolve().parent.parent / "bip/bip-XXXX"
sys.path.insert(0, str(BIP))
import reference as ref  # noqa: E402

COMPACT_SIZES = (0, 1, 252, 253, 254, 255, 256, 65534, 65535, 65536, 2**25, 2**32 - 1, 2**32, 2**64 - 1)

POINT, SEQUENCE, OUTPUT = b"\x11" * 32 + bytes(4), b"\xff" * 4, (5000).to_bytes(8, "little") + b"\x01\x51"
INPUT = POINT + b"\0" + SEQUENCE
BODY = b"\1" + INPUT + b"\1" + OUTPUT


def segwit(body, witnesses, marker=b"\0\1"):
    return VERSION + marker + body + witnesses + LOCK


def valid(core, rust):
    legacy = list(block_transactions(Path(core, "src/bench/data/block413567.raw").read_bytes()))
    block = next(Path(rust, "primitives/tests/data").glob("testnet_block_*.raw")).read_bytes()
    coinbase = next(block_transactions(block))
    rows = json.loads(Path(core, "src/test/data/tx_valid.json").read_text())
    bip143 = next(row[1] for row in rows if len(row) > 1 and row[1].startswith("01000000000102e9b542c5"))
    yield "mainnet transaction in block 413567, basic encoding", min(legacy[1:], key=len)
    yield "testnet coinbase transaction, extended encoding", coinbase
    yield "signed transaction of the P2WSH example with SINGLE|ANYONECANPAY in BIP 143", bytes.fromhex(bip143)
    yield "smallest transaction with an input and an output, 60 bytes", VERSION + b"\1" + INPUT + b"\1" + bytes(9) + LOCK
    yield "64 bytes, which BIP 54 would make invalid", one_input(outputs=((5000, b"\x51" * 4),))
    yield "scriptPubKey of 252 bytes, the longest with a length of one byte", one_input(outputs=((0, b"\x51" * 252),))
    yield "scriptPubKey of 253 bytes, the shortest with a length of three bytes", one_input(outputs=((0, b"\x51" * 253),))
    yield "253 witness items, so a count of three bytes", one_input(witness=[b"\x51"] * 253)
    yield "witness with one empty item, which is not an empty witness", one_input(witness=[b""])
    two = b"\2" + INPUT + b"\x22" + INPUT[1:] + b"\1" + OUTPUT
    yield "two inputs, of which only the second has a witness", segwit(two, b"\0\1\1\x51")
    yield "largest version and lock time", b"\xff" * 4 + BODY + b"\xff" * 4


def invalid():
    yield "input count 1 in three bytes", VERSION + b"\xfd\1\0" + BODY[1:] + LOCK
    yield "input count 1 in five bytes", VERSION + b"\xfe\1\0\0\0" + BODY[1:] + LOCK
    yield "input count 1 in nine bytes", VERSION + b"\xff\1\0\0\0\0\0\0\0" + BODY[1:] + LOCK
    yield "scriptSig length 0 in three bytes", VERSION + b"\1" + POINT + b"\xfd\0\0" + SEQUENCE + b"\1" + OUTPUT + LOCK
    yield "output count 1 in three bytes", VERSION + b"\1" + INPUT + b"\xfd\1\0" + OUTPUT + LOCK
    yield "scriptPubKey length 252 in three bytes", VERSION + b"\1" + INPUT + b"\1" + bytes(8) + b"\xfd\xfc\0" + b"\x51" * 252 + LOCK
    yield "witness item count 1 in three bytes", segwit(BODY, b"\xfd\1\0\1\x51")
    yield "witness item length 1 in three bytes", segwit(BODY, b"\1\xfd\1\0\x51")
    yield "marker in three bytes", segwit(BODY, b"\1\1\x51", marker=b"\xfd\0\0\1")
    yield "flag 0", segwit(BODY, b"\1\1\x51", marker=b"\0\0")
    yield "flag 2, without the bit for witnesses", segwit(BODY, b"", marker=b"\0\2")
    yield "flag 3, with an unknown bit next to the one for witnesses", segwit(BODY, b"\1\1\x51", marker=b"\0\3")
    yield "extended encoding, but the witness is empty", segwit(BODY, b"\0")
    yield "extended encoding of two inputs, but both witnesses are empty", segwit(b"\2" + INPUT * 2 + b"\1" + OUTPUT, b"\0\0")
    yield "no outputs", VERSION + b"\1" + INPUT + b"\0" + LOCK
    yield "extended encoding without outputs", segwit(b"\1" + INPUT + b"\0", b"\1\1\x51")
    yield "no inputs and no outputs", VERSION + b"\0\0" + LOCK
    yield "extended encoding without inputs, which rust-bitcoin writes and accepts", segwit(b"\0\1" + OUTPUT, b"")
    yield "truncated in the version", VERSION[:3]
    yield "truncated after the marker", VERSION + b"\0"
    yield "truncated in the lock time", VERSION + BODY + LOCK[:3]
    yield "scriptSig length far beyond the end", VERSION + b"\1" + POINT + b"\xff" * 9
    yield "missing witness of the second input", segwit(b"\2" + INPUT * 2 + b"\1" + OUTPUT, b"\1\1\x51")


def incomplete():
    yield "no inputs and one output", VERSION + b"\0\1" + OUTPUT + LOCK
    yield "no inputs and two outputs", VERSION + b"\0\2" + OUTPUT * 2 + LOCK
    yield "one input and no outputs", VERSION + b"\1" + INPUT + b"\0" + LOCK
    # The transaction in the theorem `encodings_overlap`.
    rest = bytes(29) + b"\xff" * 4 + b"\1" + bytes(8) + b"\1\x51\1\1\x51"
    yield (
        "no inputs and one output, and the same bytes are also a transaction in the extended encoding",
        VERSION + b"\0\1" + (1).to_bytes(8, "little") + cs(len(rest)) + rest + LOCK,
    )


def merkle_root(hashes):
    while len(hashes) > 1:
        hashes += hashes[-1:] * (len(hashes) % 2)
        hashes = [ref.sha256d(a + b) for a, b in zip(hashes[::2], hashes[1::2])]
    return hashes[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("core-dir", "rust-dir", "core-harness", "rust-harness", "oracle"):
        parser.add_argument(f"--{name}", type=Path, required=True)
    args = parser.parse_args()

    def results(txs):
        frames = b"".join(len(tx).to_bytes(4, "little") + tx for tx in txs)
        core, rust, model = (run(p, frames, len(txs)) for p in (args.core_harness, args.rust_harness, args.oracle))
        assert [f"{c}\t{r}" for c, r in zip(core, rust)] == model
        return [(*c.split("\t")[1:3], r) for c, r in zip(core, rust)]

    # The hashes are checked against a block, whose header commits to every txid in it.
    block = Path(args.core_dir, "src/bench/data/block413567.raw").read_bytes()
    assert merkle_root([ref.txid(ref.decode(tx)[0]) for tx in block_transactions(block)]) == block[36:68]

    vectors = {"valid": [], "invalid": [], "incomplete": []}
    cases = list(valid(args.core_dir, args.rust_dir))
    for (comment, data), (p2p, _, rust) in zip(cases, results([tx for _, tx in cases])):
        assert p2p == rust and p2p.startswith("0 "), comment
        tx, _ = ref.decode(data)
        ids = {"txid": ref.txid(tx)[::-1].hex(), "wtxid": ref.wtxid(tx)[::-1].hex()}
        sizes = {"stripped_size": len(ref.encode_basic(tx)), "weight": ref.weight(tx)}
        vectors["valid"].append({"comment": comment, "hex": data.hex(), **ids, **sizes, "tx": ref.to_json(tx)})
    cases = list(invalid())
    for (comment, data), (p2p, _, rust) in zip(cases, results([tx for _, tx in cases])):
        assert p2p == "-" and (rust == "-") == ("rust-bitcoin" not in comment), comment
        vectors["invalid"].append({"comment": comment, "hex": data.hex()})
    cases = list(incomplete())
    for (comment, data), (p2p, basic, _) in zip(cases, results([tx for _, tx in cases])):
        assert basic.startswith("0 "), comment
        both = {"basic": ref.to_json(ref.decode_basic(data)[0]), "decode": None}
        if p2p != "-":
            both["decode"] = ref.to_json(ref.decode(data)[0])
        vectors["incomplete"].append({"comment": comment, "hex": data.hex(), **both})

    sizes = {"valid": [], "invalid": []}
    for n in COMPACT_SIZES:
        sizes["valid"].append({"value": str(n), "hex": cs(n).hex()})
        for size, prefix in ((2, b"\xfd"), (4, b"\xfe"), (8, b"\xff")):
            if len(cs(n)) < 1 + size and n < 1 << 8 * size:
                sizes["invalid"].append({"comment": f"{n} in {1 + size} bytes", "hex": (prefix + n.to_bytes(size, "little")).hex()})
    for data in ("", "fd", "fdfd", "fe000001", "ff00000000010000"):
        sizes["invalid"].append({"comment": "truncated", "hex": data})

    for name, value in (("compact_size.json", sizes), ("transactions.json", vectors)):
        (BIP / name).write_text(json.dumps(value, indent=2) + "\n")
        print(name, {group: len(entries) for group, entries in value.items()})


if __name__ == "__main__":
    main()
