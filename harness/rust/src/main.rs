//! Runs rust-bitcoin's own transaction decoder over framed inputs.
//!
//! Reads the frames that `harness/core/harness.cpp` describes and prints one result per line in the
//! same format. Frames up to 128 KiB are also decoded in chunks, and ` CHUNKING` is added to the line
//! if any way of chunking gives another result.

use std::fmt::Write as _;
use std::io::{self, BufWriter, Read, Write};

use bitcoin_consensus_encoding::{decode_from_slice_unbounded, encode_to_vec, Decode, Decoder};
use bitcoin_primitives::Transaction;

fn hex(out: &mut String, bytes: &[u8]) {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    for b in bytes {
        out.push(DIGITS[usize::from(b >> 4)] as char);
        out.push(DIGITS[usize::from(b & 15)] as char);
    }
}

fn dump(out: &mut String, tx: &Transaction) {
    write!(out, "v{}", u32::from(tx.version)).unwrap();
    for input in &tx.inputs {
        out.push_str(" i");
        hex(out, input.previous_output.txid.as_byte_array());
        write!(out, ":{}:", input.previous_output.vout).unwrap();
        hex(out, input.script_sig.as_bytes());
        write!(out, ":{}", input.sequence.to_consensus_u32()).unwrap();
        for item in &input.witness {
            out.push(',');
            hex(out, item);
        }
    }
    for output in &tx.outputs {
        write!(out, " o{}:", output.amount.to_sat()).unwrap();
        hex(out, output.script_pubkey.as_bytes());
    }
    write!(out, " l{}", tx.lock_time.to_consensus_u32()).unwrap();
}

/// Decodes from chunks of `size` bytes, or of as many as `read_limit` asks for if `size` is 0.
/// Returns the transaction and the number of bytes consumed.
fn decode_chunked(frame: &[u8], size: usize) -> Option<(Transaction, usize)> {
    let mut decoder = Transaction::decoder();
    let mut consumed = 0;
    while consumed < frame.len() {
        let limit = if size == 0 { decoder.read_limit() } else { size };
        let end = frame.len().min(consumed + limit);
        let mut chunk = &frame[consumed..end];
        let ready = decoder.push_bytes(&mut chunk).ok()?.is_ready();
        // Asking for `read_limit` bytes must never read past the end of the transaction.
        assert!(size != 0 || chunk.is_empty(), "read_limit over-reads");
        consumed = end - chunk.len();
        if ready {
            break;
        }
    }
    decoder.end().ok().map(|tx| (tx, consumed))
}

fn main() -> io::Result<()> {
    let mut input = Vec::new();
    io::stdin().lock().read_to_end(&mut input)?;
    let mut frames = input.as_slice();
    let mut out = BufWriter::new(io::stdout().lock());

    while let Some((header, rest)) = frames.split_first_chunk::<4>() {
        let (frame, rest) = rest.split_at(u32::from_le_bytes(*header) as usize);
        frames = rest;

        let mut line = String::new();
        let mut remaining = frame;
        let result = decode_from_slice_unbounded::<Transaction>(&mut remaining).ok();
        let whole = result.map(|tx| (tx, frame.len() - remaining.len()));
        let chunking_matters = frame.len() <= 1 << 17
            && [0, 1, 2, 7, 64].iter().any(|size| decode_chunked(frame, *size) != whole);
        match whole {
            Some((tx, _)) => {
                write!(line, "{} ", remaining.len()).unwrap();
                dump(&mut line, &tx);
                if encode_to_vec(&tx) != frame[..frame.len() - remaining.len()] {
                    line.push_str(" NOT-CANONICAL");
                }
            }
            None => line.push('-'),
        }
        if chunking_matters {
            line.push_str(" CHUNKING");
        }
        writeln!(out, "{line}")?;
    }
    out.flush()
}
