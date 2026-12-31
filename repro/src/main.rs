use bitcoin_consensus_encoding::{ArrayDecoder, CompactSizeU64Decoder, Decoder};

fn main() {
    let mut decoder = CompactSizeU64Decoder::new();
    println!("CompactSize, after its last byte: {:?}", decoder.push_bytes(&mut &[5u8][..]));
    println!("CompactSize, after an empty slice: {:?}", decoder.push_bytes(&mut &[][..]));

    let mut decoder = ArrayDecoder::<1>::new();
    println!("Array, after its last byte: {:?}", decoder.push_bytes(&mut &[5u8][..]));
    println!("Array, after an empty slice: {:?}", decoder.push_bytes(&mut &[][..]));
}
