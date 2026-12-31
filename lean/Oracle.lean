import TxEncoding.Decoders

/-!
Runs the models over the frames `harness/core/harness.cpp` describes. Prints the four fields of the
Core harness followed by the one of the rust-bitcoin harness.
-/

open TxEncoding

def hexDigit (n : UInt8) : Char := if n < 10 then Char.ofNat (48 + n.toNat) else Char.ofNat (87 + n.toNat)

def hex (b : Bytes) : String :=
  b.foldl (fun s (x : UInt8) => (s.push (hexDigit (x >>> 4))).push (hexDigit (x &&& 15))) ""

def dump (t : Tx) : String :=
  let ins := t.vin.map fun i =>
    s!" i{hex i.prevout.txid}:{i.prevout.vout}:{hex i.scriptSig}:{i.sequence}" ++
      String.join (i.witness.map ("," ++ hex ·))
  let outs := t.vout.map fun o => s!" o{o.value}:{hex o.scriptPubKey}"
  s!"v{t.version}{String.join ins}{String.join outs} l{t.lockTime}"

/-- As in the harnesses, note if the encoder does not reproduce the bytes consumed. -/
def result (enc : Tx → Bytes) (b : Bytes) : Option (Tx × Bytes) → String
  | none => "-"
  | some (t, r) =>
    let note := if enc t ++ r = b then "" else " NOT-CANONICAL"
    s!"{r.length} {dump t}{note}"

def line (b : Bytes) : String :=
  let full := coreDecode TX_WITH_WITNESS b
  let verdict := match full with
    | none => "-"
    | some (t, _) => if checkTransaction t then "valid" else "invalid"
  "\t".intercalate [result encode b full, result encode b (coreDecode TX_WITH_WITNESS_P2P b),
    result encodeBasic b (coreDecode TX_NO_WITNESS b), verdict, result rustEncode b (rustDecode b)]

partial def run (stdin stdout : IO.FS.Stream) : IO Unit := do
  let header ← stdin.read 4
  if header.size < 4 then return
  let size := leNat header.toList
  let mut frame := ByteArray.empty
  while frame.size < size do
    let more ← stdin.read (USize.ofNat (size - frame.size))
    if more.isEmpty then throw (IO.userError "truncated frame")
    frame := frame ++ more
  stdout.putStr (line frame.toList ++ "\n")
  run stdin stdout

def main : IO Unit := do run (← IO.getStdin) (← IO.getStdout)
