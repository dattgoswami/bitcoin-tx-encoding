```
  BIP: ?
  Layer: Peer Services
  Title: CompactSize and Transaction Encoding
  Authors: Datt Goswami <dattgoswami@gmail.com>
  Status: Draft
  Type: Specification
  Assigned: ?
  License: BSD-2-Clause
  Requires: 141, 144
```

## Abstract

This document specifies the CompactSize integer encoding and the two encodings of a Bitcoin
transaction, including which byte strings a decoder must reject. It describes what Bitcoin Core does
today and changes no consensus rule.

## Motivation

A transaction is identified by a hash of its encoding, so all implementations have to agree on that
encoding to the byte. The rules are spread over several BIPs, and some are only in Bitcoin Core's
source code.

**CompactSize has no specification.** About 30 BIPs use it, under the names CompactSize, compact
size, `var_int` and varint. BIPs [36][BIP36], [138][BIP138], [155][BIP155] and [174][BIP174] link to
a community wiki for its definition, others describe it in a sentence, and most say nothing.
[BIP 337][BIP337] gives a definition that differs from the one its own reference implementation uses:
it encodes 253 in one byte, and starts longer encodings with the bytes 254 and 255 instead of 253,
254 and 255.

**What to do with a non-minimal CompactSize is not specified.** Bitcoin Core rejects it since version
0.9.0. [BIP 152][BIP152] leaves its use undefined, and [BIP 174][BIP174] forbids it for one field.

**BIP 144 specifies the sender but not the receiver.** It says that "if the witness is empty, the old
serialization format must be used". Until [July 2019][bips 782] it said "should be used". It has never
said that a receiver has to reject a transaction that breaks this rule. Both Bitcoin Core and
rust-bitcoin accepted such transactions for a time, in versions released before that change:

- Bitcoin Core rejected them in version 0.13, accepted them from 0.14.0 to 0.18.0, and rejects them
  again [since 0.18.1][Core 14039].
- rust-bitcoin accepted them from version 0.8.0 to 0.14.0, and rejects them
  [since 0.14.1][rust-bitcoin f0221fb].

BIP 144 also does not say what to do with an unknown flag.

**Transactions without inputs are ambiguous.** Software exchanges them while a transaction is being
built. In that case the two encodings overlap, and implementations resolve this in different ways.

## Specification

The key words "MUST", "MUST NOT", "SHOULD" and "MAY" are to be interpreted as described in RFC 2119.

All integers are unsigned and little-endian unless stated otherwise.

### CompactSize

A CompactSize encodes an integer from 0 to 2<sup>64</sup>-1.

| Value                                         | Encoding                               | Size    |
|-----------------------------------------------|----------------------------------------|---------|
| 0 to 252                                      | the value in 1 byte                    | 1 byte  |
| 253 to 2<sup>16</sup>-1                       | `0xfd`, then the value in 2 bytes      | 3 bytes |
| 2<sup>16</sup> to 2<sup>32</sup>-1            | `0xfe`, then the value in 4 bytes      | 5 bytes |
| 2<sup>32</sup> to 2<sup>64</sup>-1            | `0xff`, then the value in 8 bytes      | 9 bytes |

An encoder MUST use the row that contains the value. A decoder MUST reject an encoding that uses
another row, for example `0xfd 0x01 0x00` for 1.

CompactSize is not the encoding that Bitcoin Core calls `VARINT`, which uses 7 bits of each byte and
appears in its database.

### Transaction

`bytes` stands for a CompactSize with the number of bytes that follow, and then these bytes.

An **input** is

| Field        | Type       |
|--------------|------------|
| `txid`       | 32 bytes   |
| `vout`       | 4 bytes    |
| `script_sig` | `bytes`    |
| `sequence`   | 4 bytes    |

An **output** is

| Field           | Type                  |
|-----------------|-----------------------|
| `value`         | 8 bytes, signed       |
| `script_pubkey` | `bytes`               |

A **witness** belongs to one input. It is a CompactSize with the number of items, and then each item as
`bytes`. The witness of an input is empty if it has no items. A witness with one item of zero bytes is
not empty.

The **basic encoding** and the **extended encoding** of a transaction are

| Field       | Type                                        | Basic | Extended |
|-------------|---------------------------------------------|-------|----------|
| `version`   | 4 bytes                                     | yes   | yes      |
| `marker`    | 1 byte, `0x00`                              |       | yes      |
| `flag`      | 1 byte, `0x01`                              |       | yes      |
| `inputs`    | CompactSize with their number, then each    | yes   | yes      |
| `outputs`   | CompactSize with their number, then each    | yes   | yes      |
| `witnesses` | the witness of each input, in order         |       | yes      |
| `lock_time` | 4 bytes                                     | yes   | yes      |

#### Encoding

An encoder MUST use the extended encoding if the witness of any input is not empty, and MUST use the
basic encoding otherwise. The exceptions are the hash for the txid and protocols that ask for a
transaction without its witnesses. These always use the basic encoding.

#### Decoding

A decoder reads `version` and then one CompactSize.

- If it is not zero, it is the number of inputs in the basic encoding.
- If it is zero, it is the marker, and the next byte is the flag. The transaction is in the extended
  encoding if the flag is `0x01`.

A decoder MUST reject the transaction if

1. any CompactSize is not minimal,
2. the marker is followed by a flag other than `0x01`,
3. it has no inputs or no outputs,
4. it is in the extended encoding and the witness of every input is empty, or
5. it is truncated.

A decoder MAY reject a transaction whose weight is over 4,000,000, as no block can contain it. It
MUST NOT reject any other transaction because of a count or a length. A decoder can also apply
consensus rules that need no context, such as the limit on the value of the outputs.

A count or length can be far larger than the data that follows. Decoders SHOULD NOT allocate memory
for it before checking it against the limits above or against the data they have.

The encoding does not need a length in front. Whether something can follow a transaction is up to the
format that contains it.

### Hashes and size

The txid is the double SHA256 of the basic encoding. The wtxid is the double SHA256 of the encoding
that an encoder has to use according to this document. They are equal if every witness is empty.
[BIP 141][BIP141] defines what the coinbase transaction has in place of its wtxid in the witness
commitment.

The stripped size is the size of the basic encoding. The weight is 3 times the stripped size plus the
size of the encoding that an encoder has to use.

### Incomplete transactions

A transaction without inputs or without outputs is never valid, but software exchanges such
transactions while they are being built. This section applies to formats and interfaces for that
purpose. It does not apply to transactions from peers or in blocks.

Without inputs, the two encodings overlap. These bytes

```
0200000000010100000000000000
2f0000000000000000000000000000000000000000000000000000000000ffffffff010000000000000000015101015100000000
```

are the extended encoding of a transaction with one input and one output, and also the basic encoding
of a transaction with no inputs and one output.

- An incomplete transaction MUST be in the basic encoding.
- A format that can contain one MUST specify that its transactions are in the basic encoding, as
  [BIP 174][BIP174] does.
- An interface that accepts both encodings SHOULD let its user say which one is meant.

## Properties

These follow from the specification. They have been proved in Lean for models of the decoders of
Bitcoin Core and rust-bitcoin.

1. Decoding an encoded transaction gives back the transaction.
2. Every transaction has one encoding that decoders accept. Third parties cannot change the encoding of
   a transaction without changing the transaction.
3. No encoding of a transaction with inputs is a prefix of the encoding of another transaction with
   inputs, whether they are basic or extended.
4. Two transactions with the same basic encoding differ in their witnesses at most. So the txid commits
   to everything else, and the wtxid commits to everything, as far as SHA256 is collision resistant.
5. The stripped size of a transaction with an input and an output is at least 60 bytes.
6. A transaction with an input and an output whose stripped size is 64 bytes has exactly one of
   each, and exactly 4 bytes of script in `script_sig` and `script_pubkey` together.
   [BIP 54][BIP54] proposes to make these transactions invalid.

## Rationale

**Why specify what is already deployed?** The behaviour can be found in the source code of Bitcoin
Core, but it is not clear from there which parts others have to follow. The history of the rule on
empty witnesses shows that implementations, Bitcoin Core included, lose rules that are written down
nowhere.

**Why reject what could be understood?** If a decoder accepts a second encoding of a transaction,
others can change the size of the transaction as it is relayed. An implementation that hashes the
bytes it received also computes another wtxid than one that encodes the transaction again.

**Why reject unknown flags?** [BIP 144][BIP144] has the flag so that more data can be added to
transactions later. A decoder that does not know the flag does not know where that data is, so it
cannot find the end of the transaction. Another document can define more flags.

**Why no limits on counts and lengths?** The existing ones differ. Bitcoin Core allows lengths up to
33,554,432, and its development branch also allows at most 24,390 inputs and 111,111 outputs.
rust-bitcoin allows 4,000,000 of each. No transaction within the weight limit reaches any of them, so
they make no difference to valid transactions.

**Why not use the extended encoding for transactions without inputs?** This is what rust-bitcoin does.
It removes the ambiguity between implementations that agree on it, but Bitcoin Core rejects the
result, and it is not the basic encoding that BIP 174 requires.

## Backward Compatibility

This document describes the encodings in use. No valid transaction becomes invalid, and none changes
its txid or wtxid.

| Implementation        | Difference from this document                                                |
|-----------------------|------------------------------------------------------------------------------|
| Bitcoin Core          | None for transactions from peers and in blocks. Elsewhere, its decoder accepts transactions without outputs, and ones with neither inputs nor outputs. |
| rust-bitcoin          | Uses the extended encoding for transactions without inputs, and accepts it.  |

This was tested with Bitcoin Core at commit `bc8779d0269c` and rust-bitcoin at commit `127eb68fccf4`.

## Reference Implementation

[reference.py](bip-XXXX/reference.py) implements this document. It was compared with Bitcoin Core on
268,548 inputs.

## Test Vectors

- [compact_size.json](bip-XXXX/compact_size.json) has values with their encoding, and encodings that
  must be rejected.
- [transactions.json](bip-XXXX/transactions.json) has valid transactions with their hashes and sizes,
  encodings that must be rejected, and incomplete transactions with the result of decoding them in both
  ways.

Running `reference.py` checks all of them.

## Acknowledgements

Pieter Wuille and Eric Lombrozo wrote BIP 144. The [btc-verified][btc-verified] project proved a
transaction codec modelled on Bitcoin Core 28.0 correct before this work, and [bitcoinfuzz][bitcoinfuzz]
found several differences between implementations.

## Copyright

This document is licensed under the 2-clause BSD license.

[BIP36]: bip-0036.mediawiki
[BIP54]: bip-0054.md
[BIP138]: bip-0138.md
[BIP141]: bip-0141.mediawiki
[BIP144]: bip-0144.mediawiki
[BIP152]: bip-0152.mediawiki
[BIP155]: bip-0155.mediawiki
[BIP174]: bip-0174.mediawiki
[BIP337]: bip-0337.mediawiki
[Core 14039]: https://github.com/bitcoin/bitcoin/pull/14039
[bips 782]: https://github.com/bitcoin/bips/pull/782
[rust-bitcoin f0221fb]: https://github.com/rust-bitcoin/rust-bitcoin/commit/f0221fb79bc5c92d7905896cde480a011cd5129a
[btc-verified]: https://github.com/ProofOfKeags/btc-verified
[bitcoinfuzz]: https://github.com/bitcoinfuzz/bitcoinfuzz
