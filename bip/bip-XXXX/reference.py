#!/usr/bin/env python3
"""Reference implementation of BIP XXXX. Run it to check the test vectors next to it."""

import hashlib
import json
from dataclasses import dataclass, field
from pathlib import Path


class InvalidEncoding(ValueError):
    pass


@dataclass
class TxIn:
    txid: bytes  # in the order it is serialized and hashed, not reversed as for display
    vout: int
    script_sig: bytes
    sequence: int
    witness: list[bytes] = field(default_factory=list)


@dataclass
class TxOut:
    value: int
    script_pubkey: bytes


@dataclass
class Tx:
    version: int
    inputs: list[TxIn]
    outputs: list[TxOut]
    lock_time: int


# Encoding


def compact_size(n):
    if n < 0xFD:
        return n.to_bytes(1, "little")
    if n <= 0xFFFF:
        return b"\xfd" + n.to_bytes(2, "little")
    if n <= 0xFFFFFFFF:
        return b"\xfe" + n.to_bytes(4, "little")
    return b"\xff" + n.to_bytes(8, "little")


def var_bytes(b):
    return compact_size(len(b)) + b


def encode_inputs_and_outputs(tx):
    out = compact_size(len(tx.inputs))
    for i in tx.inputs:
        out += i.txid + i.vout.to_bytes(4, "little") + var_bytes(i.script_sig) + i.sequence.to_bytes(4, "little")
    out += compact_size(len(tx.outputs))
    for o in tx.outputs:
        out += o.value.to_bytes(8, "little", signed=True) + var_bytes(o.script_pubkey)
    return out


def encode_basic(tx):
    return tx.version.to_bytes(4, "little") + encode_inputs_and_outputs(tx) + tx.lock_time.to_bytes(4, "little")


def encode_extended(tx):
    out = tx.version.to_bytes(4, "little") + b"\x00\x01" + encode_inputs_and_outputs(tx)
    for i in tx.inputs:
        out += compact_size(len(i.witness)) + b"".join(var_bytes(item) for item in i.witness)
    return out + tx.lock_time.to_bytes(4, "little")


def encode(tx):
    return encode_extended(tx) if any(i.witness for i in tx.inputs) else encode_basic(tx)


# Decoding


class Reader:
    def __init__(self, data, pos=0):
        self.data, self.pos = data, pos

    def take(self, n):
        if len(self.data) - self.pos < n:
            raise InvalidEncoding("truncated")
        self.pos += n
        return self.data[self.pos - n : self.pos]

    def integer(self, size, signed=False):
        return int.from_bytes(self.take(size), "little", signed=signed)

    def compact_size(self):
        first = self.integer(1)
        if first < 0xFD:
            return first
        size, least = {0xFD: (2, 0xFD), 0xFE: (4, 0x10000), 0xFF: (8, 0x100000000)}[first]
        n = self.integer(size)
        if n < least:
            raise InvalidEncoding("CompactSize is not minimal")
        return n

    def var_bytes(self):
        return self.take(self.compact_size())

    def inputs(self, count):
        return [TxIn(self.take(32), self.integer(4), self.var_bytes(), self.integer(4)) for _ in range(count)]

    def outputs(self):
        return [TxOut(self.integer(8, signed=True), self.var_bytes()) for _ in range(self.compact_size())]


def decode(data, pos=0):
    """Decode the transaction at `pos`. Return it and the position after it."""
    r = Reader(data, pos)
    version = r.integer(4)
    count = r.compact_size()
    extended = count == 0
    if extended:
        if r.integer(1) != 1:
            raise InvalidEncoding("no inputs, or an unknown flag")
        count = r.compact_size()
        if count == 0:
            raise InvalidEncoding("no inputs")
    inputs = r.inputs(count)
    outputs = r.outputs()
    if not outputs:
        raise InvalidEncoding("no outputs")
    if extended:
        for i in inputs:
            i.witness = [r.var_bytes() for _ in range(r.compact_size())]
        if not any(i.witness for i in inputs):
            raise InvalidEncoding("extended encoding without a witness")
    return Tx(version, inputs, outputs, r.integer(4)), r.pos


def decode_basic(data, pos=0):
    """Decode a transaction that is known to be in the basic encoding, and may be incomplete."""
    r = Reader(data, pos)
    version = r.integer(4)
    inputs = r.inputs(r.compact_size())
    return Tx(version, inputs, r.outputs(), r.integer(4)), r.pos


# Hashes and size


def sha256d(b):
    return hashlib.sha256(hashlib.sha256(b).digest()).digest()


def txid(tx):
    return sha256d(encode_basic(tx))


def wtxid(tx):
    return sha256d(encode(tx))


def weight(tx):
    return 3 * len(encode_basic(tx)) + len(encode(tx))


# Test vectors


def to_json(tx):
    return {
        "version": tx.version,
        "inputs": [
            {
                "txid": i.txid[::-1].hex(),
                "vout": i.vout,
                "script_sig": i.script_sig.hex(),
                "sequence": i.sequence,
                "witness": [item.hex() for item in i.witness],
            }
            for i in tx.inputs
        ],
        "outputs": [{"value": o.value, "script_pubkey": o.script_pubkey.hex()} for o in tx.outputs],
        "lock_time": tx.lock_time,
    }


def rejects(decoder, data):
    try:
        decoder(data)
    except InvalidEncoding:
        return True
    return False


def main():
    here = Path(__file__).resolve().parent
    vectors = json.loads((here / "compact_size.json").read_text())
    for v in vectors["valid"]:
        data, n = bytes.fromhex(v["hex"]), int(v["value"])
        assert compact_size(n) == data, v
        r = Reader(data)
        assert (r.compact_size(), r.pos) == (n, len(data)), v
    for v in vectors["invalid"]:
        assert rejects(lambda data: Reader(data).compact_size(), bytes.fromhex(v["hex"])), v

    vectors = json.loads((here / "transactions.json").read_text())
    for v in vectors["valid"]:
        data = bytes.fromhex(v["hex"])
        tx, end = decode(data)
        assert end == len(data) and encode(tx) == data and to_json(tx) == v["tx"], v["comment"]
        assert txid(tx)[::-1].hex() == v["txid"] and wtxid(tx)[::-1].hex() == v["wtxid"], v["comment"]
        assert weight(tx) == v["weight"] and len(encode_basic(tx)) == v["stripped_size"], v["comment"]
    for v in vectors["invalid"]:
        assert rejects(decode, bytes.fromhex(v["hex"])), v["comment"]
    for v in vectors["incomplete"]:
        data = bytes.fromhex(v["hex"])
        tx, end = decode_basic(data)
        assert end == len(data) and encode_basic(tx) == data and to_json(tx) == v["basic"], v["comment"]
        if v["decode"] is None:
            assert rejects(decode, data), v["comment"]
        else:
            assert to_json(decode(data)[0]) == v["decode"], v["comment"]
    print("all test vectors pass")


if __name__ == "__main__":
    main()
