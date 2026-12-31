# Bitcoin transaction encoding: specification and verification

Bitcoin Core (C++) and rust-bitcoin (Rust) each have their own decoder for transactions. If they
disagree on any byte string, nodes and wallets disagree about what a transaction is. This repository
has

- a [draft BIP](bip/bip-compactsize-transaction-encoding.md) that specifies the encoding, with a
  reference implementation and test vectors,
- proofs in Lean 4 of exactly which bytes each of the two decoders accepts, and where they differ,
- tests that tie these proofs to the real code of both projects,
- [patches](patches) for a bug in rust-bitcoin and an error in BIP 337.

## Results

**The decoders agree on every transaction that matters for consensus.** On transactions with inputs,
rust-bitcoin accepts exactly what Core decodes, passes `CheckTransaction`, and is within the block
weight limit. No input is read by both as two different transactions.

**They differ on transactions without inputs.** rust-bitcoin writes and accepts an encoding for them
that Core always rejects. rust-bitcoin documents this as deliberate. Such transactions are never
valid, but wallets exchange them while building one.

**Without inputs, the two encodings overlap.** There are 66 bytes that are both a SegWit transaction
with one input and an unfinished transaction with none.

**A bug in rust-bitcoin**, found by a failing proof. `Decoder::push_bytes` documents that a decoder that
is ready stays ready. The two CompactSize decoders ask for more data if they are then given an empty
slice. Nothing in rust-bitcoin does that, so it affects only other code that drives a decoder itself.
`cargo run` in [`repro`](repro) shows it.

**An error in BIP 337.** It describes a CompactSize that differs from the one its own reference
implementation uses.

## What is proved, and what is tested

| Claim | About | How |
|---|---|---|
| CompactSize round trips, has one accepted encoding per value, and does not depend on how the input is split into chunks | rust-bitcoin's code, with the fix for the bug above | Proved with Kani, for all inputs |
| CompactSize round trips and has one accepted encoding per value | the text of Core's functions, with short replacements for the functions that read and write integers | Proved with ESBMC, for all inputs |
| The same | Core's code as compiled | Tested on all 4,295,033,085 encodings of 1, 3 and 5 bytes, and on a sample of those of 9 bytes |
| Which bytes the transaction decoders accept, and where they differ | Lean models of the decoders | Proved in Lean, for all inputs |
| The models match the real decoders | both codebases | **Tested** on 268,548 inputs, comparing every field |

The last row is the weak point. The theorems are about models written by hand from the source, and the
link from the models to the code is a test and not a proof. To see how good that test is,
`harness/fault_injection.py` puts 16 bugs into copies of the two codebases, one at a time. The test
notices all of them.

Not covered: the rest of a block or of the P2P protocol, scripts, memory use, and inputs over 4 GiB.
For whole transactions, decoding in chunks is tested and not proved.

What has to be trusted: the Lean kernel, Kani, ESBMC, the compilers, and the statements of the theorems.
The theorems use Lean's three standard axioms and no others.

### Main theorems

They are in [`Theorems.lean`](lean/TxEncoding/Theorems.lean), [`Exactness.lean`](lean/TxEncoding/Exactness.lean)
and [`RustExactness.lean`](lean/TxEncoding/RustExactness.lean). The decoders they are about are in
[`Decoders.lean`](lean/TxEncoding/Decoders.lean), written to be compared with the source line by line.

| Theorem | Says |
|---|---|
| `coreDecode_exact`, `legacyDecode_exact`, `rustDecode_exact` | The bytes that Core accepts with and without witnesses, and that rust-bitcoin accepts |
| `rust_iff_core` | With inputs, rust-bitcoin accepts what Core decodes, `CheckTransaction` passes, and weighs at most 4,000,000 |
| `rust_zeroInput_core_rejects` | Core rejects every transaction without inputs that rust-bitcoin accepts |
| `never_differ` | If both accept an input, they read the same transaction and stop at the same byte |
| `encode_prefixFree`, `encodeBasic_injective` | The bytes hashed for the wtxid and the txid belong to one transaction, up to witnesses for the txid |
| `encodings_overlap` | The two encodings overlap without inputs |
| `size64` | A transaction of 64 bytes without witnesses, which BIP 54 would make invalid, has one input, one output and 4 bytes of script |

## Running it

Clone Bitcoin Core and rust-bitcoin next to this directory, with rust-bitcoin's `Cargo-recent.lock`
copied to `Cargo.lock` if you want its pinned dependencies. The results above are for Bitcoin Core at
`bc8779d0269c` and rust-bitcoin at `127eb68fccf4`.

    ESBMC=/path/to/esbmc FAULTS=1 ./verify.sh ../bitcoin ../rust-bitcoin

This needs [elan](https://github.com/leanprover/elan), a C++20 compiler, cargo and Python 3.10. `ESBMC`
(version 9.0.2 was used) and `FAULTS` are optional. Without `FAULTS` it takes about a minute and a
half the first time on a machine with 16 cores, and under a minute after that.

The Kani proofs are part of the patches for rust-bitcoin. Apply these there, and run `cargo kani`
(version 0.69.0 was used) in `consensus_encoding`.

## Related work

- [btc-verified](https://github.com/ProofOfKeags/btc-verified) proved in Lean, before this, that a
  transaction codec modelled on Bitcoin Core 28.0 round trips and is canonical. It goes much further
  into the rest of Bitcoin. New here are the model of the decoder that Core has since
  [December 2026](https://github.com/bitcoin/bitcoin/pull/36906), the model of rust-bitcoin's decoder,
  the comparison of the two, and proofs on rust-bitcoin's own code.
- [bitcoinfuzz](https://github.com/bitcoinfuzz/bitcoinfuzz) compares many Bitcoin libraries by fuzzing.
- rust-bitcoin runs Kani on its amount types and Creusot on its `internals` crate.

### Other tools considered

- **Anneal** can so far verify functions on plain numbers in crates without dependencies. The codec
  works on slices and a buffer type.
- **ReFlex** is for distributed protocols. It would suit Bitcoin's P2P protocol, not a codec.
- **Rattle** is a language of its own, so it cannot say anything about existing C++ or Rust.

## How this was made, and license

The specification, proofs, tests and patches were written with Claude Code, an AI tool. The draft BIP has
no number and has not been submitted.

[BSD-2-Clause](LICENSE). The patches are under the licenses of the projects they change.
