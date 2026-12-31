"""Transactions to run through the implementations, as raw bytes.

`corpus(core, rust)` yields `(group, bytes)`. The groups are:

real        every transaction in the test data of both checkouts, including three blocks
mutated     the same with one or two bytes or lengths changed
structured  every combination of a few choices for each field, most of them around a rule
marker      every pair of bytes after the version, and short strings of significant bytes
lengths     every length and count, in every encoding that can hold it, around where they change
limits      sizes and counts on both sides of each limit
"""

import itertools
import json
import random
from pathlib import Path

VERSION = (2).to_bytes(4, "little")
LOCK = bytes(4)
MAX_MONEY = 21_000_000 * 100_000_000


def cs(n):
    """CompactSize."""
    if n < 253:
        return bytes([n])
    if n < 1 << 16:
        return b"\xfd" + n.to_bytes(2, "little")
    if n < 1 << 32:
        return b"\xfe" + n.to_bytes(4, "little")
    return b"\xff" + n.to_bytes(8, "little")


def read_cs(b, i):
    size = {253: 2, 254: 4, 255: 8}.get(b[i], 0)
    return (int.from_bytes(b[i + 1 : i + 1 + size], "little") if size else b[i]), i + 1 + size


def walk(b, i=0):
    """Return where the transaction starting at `i` ends, and where its CompactSizes are."""
    at = []

    def number(i):
        at.append(i)
        return read_cs(b, i)

    def data(i):
        n, i = number(i)
        return i + n

    i += 4
    extended = b[i] == 0 and b[i + 1] == 1
    if extended:
        i += 2
    inputs, i = number(i)
    for _ in range(inputs):
        i = data(i + 36) + 4
    outputs, i = number(i)
    for _ in range(outputs):
        i = data(i + 8)
    if extended:
        for _ in range(inputs):
            items, i = number(i)
            for _ in range(items):
                i = data(i)
    return i + 4, at


def block_transactions(b):
    count, i = read_cs(b, 80)
    for _ in range(count):
        end, _ = walk(b, i)
        yield b[i:end]
        i = end
    assert i == len(b)


def real(core, rust):
    data = Path(core, "src/test/data")
    for name in ("tx_valid.json", "tx_invalid.json"):
        for row in json.loads((data / name).read_text()):
            if len(row) > 1:
                yield bytes.fromhex(row[1])
    for row in json.loads((data / "sighash.json").read_text())[1:]:
        yield bytes.fromhex(row[0])
    primitives = Path(rust, "primitives/tests/data")
    yield bytes.fromhex((primitives / "huge_witness.hex").read_text())
    yield from block_transactions(Path(core, "src/bench/data/block413567.raw").read_bytes())
    yield from block_transactions(next(primitives.glob("testnet_block_*.raw")).read_bytes())
    yield from block_transactions(bytes.fromhex(Path(rust, "p2p/tests/data/block_13b8a.hex").read_text()))


INTERESTING = (0, 1, 2, 3, 0x7F, 0x80, 0xFC, 0xFD, 0xFE, 0xFF)


def mutate(rng, tx):
    b = bytearray(tx)
    for _ in range(rng.choice((1, 1, 2))):
        kind = rng.randrange(7)
        i = rng.randrange(len(b)) if b else 0
        if kind == 0 and b:
            b[i] = rng.choice(INTERESTING)
        elif kind == 1 and b:
            b[i] ^= 1 << rng.randrange(8)
        elif kind == 2:
            b.insert(i, rng.choice(INTERESTING))
        elif kind == 3 and b:
            del b[i]
        elif kind == 4:
            del b[i:]
        elif kind == 5 and len(b) > 5:
            b[4:4] = bytes((0, rng.choice((0, 1, 1, 2, 3, 255))))
        elif kind == 6:
            try:
                _, at = walk(bytes(b))
                at = rng.choice(at)
                n, end = read_cs(b, at)
                b[at:end] = rng.choice(
                    (
                        b"\xfd" + (n & 0xFFFF).to_bytes(2, "little"),
                        b"\xfe" + (n & 0xFFFFFFFF).to_bytes(4, "little"),
                        b"\xff" + n.to_bytes(8, "little"),
                        cs(n + 1),
                        cs(max(n - 1, 0)),
                    )
                )
            except IndexError:
                pass
    return bytes(b)


def structured():
    null = bytes(32) + b"\xff" * 4
    a, b = b"\x11" * 32 + bytes(4), b"\x22" * 32 + bytes(4)
    prevouts = {0: [()], 1: [(null,), (a,)], 2: [(a, b), (a, a), (a, null)]}
    values = [(), (0,), (MAX_MONEY,), (MAX_MONEY + 1,), (MAX_MONEY, 1), (2**63, 2**63), (2**64 - 1,)]
    stacks = [None, [], [b""], [b"Q", b""]]
    for prefix in (b"", b"\0\0", b"\0\1", b"\0\2", b"\0\3", b"\0\x81"):
        for count, padded, script, outputs, stack, tail in itertools.product(
            (0, 1, 2), (False, True), (0, 1, 2, 100, 101), values, stacks, (0, 1, -1)
        ):
            for points in prevouts[count]:
                tx = VERSION + prefix
                tx += b"\xfd" + count.to_bytes(2, "little") if padded else cs(count)
                for point in points:
                    tx += point + cs(script) + b"\0" * script + b"\xff" * 4
                tx += cs(len(outputs))
                for value in outputs:
                    tx += value.to_bytes(8, "little") + b"\x01Q"
                if stack is not None:
                    # Only the last input has a witness, so an empty one is next to a nonempty one.
                    for i in range(count):
                        items = stack if i == count - 1 else []
                        tx += cs(len(items)) + b"".join(cs(len(x)) + x for x in items)
                tx += LOCK
                yield tx + b"\0" if tail == 1 else tx[:-1] if tail == -1 else tx


def marker():
    for pair in range(1 << 16):
        yield VERSION + pair.to_bytes(2, "big") + LOCK
    for n in range(1, 8):
        for s in itertools.product((0, 1, 2, 0xFD, 0xFF), repeat=n):
            if s[0] == 0 or n <= 4:
                yield VERSION + bytes(s) + LOCK


def one_input(script=b"", outputs=((0, b"Q"),), witness=None):
    body = b"\1" + b"\x11" * 32 + bytes(4) + cs(len(script)) + script + b"\xff" * 4
    body += cs(len(outputs)) + b"".join(v.to_bytes(8, "little") + cs(len(s)) + s for v, s in outputs)
    if witness is None:
        return VERSION + body + LOCK
    return VERSION + b"\0\1" + body + cs(len(witness)) + b"".join(cs(len(x)) + x for x in witness) + LOCK


def lengths():
    point, sequence, output = b"\x11" * 32 + bytes(4), b"\xff" * 4, bytes(8) + b"\1Q"
    start, outputs = b"\1" + point, sequence + b"\1" + output
    for n in (0, 1, 252, 253, 254, 255, 256, 65534, 65535, 65536, 65537):
        for size, prefix in ((1, b""), (2, b"\xfd"), (4, b"\xfe"), (8, b"\xff")):
            if n >= (253 if size == 1 else 1 << 8 * size):
                continue
            length = prefix + n.to_bytes(size, "little")
            data = length + b"\0" * n
            if n < 1000:
                inputs = b"".join(i.to_bytes(36, "little") + b"\0" + sequence for i in range(n))
                yield VERSION + length + inputs + b"\1" + output + LOCK
                yield VERSION + b"\0\1" + length + inputs + b"\1" + output + b"\1\0" * n + LOCK
            yield VERSION + start + data + outputs + LOCK
            yield VERSION + start + b"\0" + sequence + length + output * n + LOCK
            yield VERSION + start + b"\0" + sequence + b"\1" + bytes(8) + data + LOCK
            yield VERSION + b"\0\1" + start + b"\0" + outputs + data + LOCK  # n empty witness items
            yield VERSION + b"\0\1" + start + b"\0" + outputs + b"\1" + data + LOCK


def limits(quick):
    # The block weight limit: a transaction with no witness weighs four times its size.
    for n in range(999_930, 999_942):
        yield one_input(outputs=((0, b"\0" * n),))
    # With a witness, each witness byte weighs one unit.
    for n in () if quick else range(3_999_735, 3_999_760):
        yield one_input(witness=[b"\0" * n])
    # Core's own limits on the number of inputs and outputs. With 24389 inputs and an output, the
    # transaction still fits in a block.
    for n in (24390, 24391) if quick else (24389, 24390, 24391):
        inputs = b"".join(i.to_bytes(32, "little") + bytes(9) for i in range(n))
        yield VERSION + cs(n) + inputs + b"\1" + bytes(8) + b"\1Q" + LOCK
        yield VERSION + cs(n) + inputs + b"\0" + LOCK
    for n in (111110, 111111, 111112):
        yield one_input(outputs=((0, b""),) * n)
        yield VERSION + b"\0\1\0" + cs(n) + bytes(9) * n + LOCK
    # Counts and lengths that claim more than there is.
    for n in (3_999_999, 4_000_000, 4_000_001, 0x1FFFFFF, 0x2000000, 0x2000001, 2**32, 2**64 - 1):
        yield VERSION + cs(n)
        yield VERSION + b"\0\1" + cs(n)
        yield one_input()[:41] + cs(n)
        yield one_input()[:47] + cs(n)
        yield one_input()[:55] + cs(n)
        yield one_input(witness=[b"Q"])[:-7] + cs(n) + LOCK


def corpus(core, rust, seed=1, quick=False):
    originals = list(real(core, rust))
    for tx in originals:
        yield "real", tx
    rng = random.Random(seed)
    small = [tx for tx in originals if len(tx) <= 1000]
    for _ in range(20_000 if quick else 150_000):
        yield "mutated", mutate(rng, rng.choice(small))
    for name, inputs in (
        ("structured", structured()),
        ("marker", marker()),
        ("lengths", lengths()),
        ("limits", limits(quick)),
    ):
        for tx in inputs:
            yield name, tx
