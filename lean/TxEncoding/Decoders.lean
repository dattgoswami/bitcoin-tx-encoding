import TxEncoding.Transaction

/-!
# The decoders of Bitcoin Core and rust-bitcoin

Each decoder follows the control flow of the implementation it models, so the two can be read side
by side. The theorems then say exactly which bytes each one accepts.

Not modelled: memory allocation, Core's `std::length_error` for a witness whose serialization
exceeds 4 GiB, and rust-bitcoin's incremental interface. The last is covered for CompactSize by the
Kani proofs and for whole transactions only by testing.
-/

namespace TxEncoding

/-! ## Constants -/

/-- `MAX_SIZE` in Bitcoin Core's `serialize.h`. -/
def MAX_SIZE : Nat := 0x02000000
def MAX_BLOCK_WEIGHT : Nat := 4000000
/-- `MAX_INPUTS_PER_BLOCK` in Core's `primitives/transaction.h`. -/
def MAX_INPUTS : Nat := MAX_BLOCK_WEIGHT / (4 * (36 + 1 + 4))
/-- `MAX_OUTPUTS_PER_BLOCK` in Core's `primitives/transaction.h`. -/
def MAX_OUTPUTS : Nat := MAX_BLOCK_WEIGHT / (4 * (8 + 1))
/-- `MAX_VEC_SIZE` and the witness limits in rust-bitcoin. -/
def RUST_MAX : Nat := 4000000
def MAX_MONEY : Nat := 21000000 * 100000000

/-! ## Bitcoin Core -/

/-- Core's `TransactionSerParams`. -/
structure SerParams where
  allowWitness : Bool
  rejectEmpty : Bool

def TX_WITH_WITNESS : SerParams := ⟨true, false⟩
def TX_WITH_WITNESS_P2P : SerParams := ⟨true, true⟩
def TX_NO_WITNESS : SerParams := ⟨false, false⟩

/-- The start of `UnserializeTransaction`: the flags and the number of inputs. -/
def readFlagsAndInputCount (allowWitness : Bool) : Decoder (UInt8 × Nat) := do
  let n ← readCompactSize MAX_SIZE
  if n = 0 ∧ allowWitness then do
    let flags ← readByte
    if flags ≠ 0 then do
      let n ← readCompactSize MAX_SIZE
      pure (flags, n)
    else pure (flags, n)
  else pure (0, n)

/-- The number of outputs. After a marker and a zero flag, Core reads nothing here and has none. -/
def readOutputCount (allowWitness : Bool) (flags : UInt8) (numInputs : Nat) : Decoder Nat :=
  if numInputs = 0 ∧ allowWitness ∧ flags = 0 then pure 0 else readCompactSize MAX_SIZE

/-- The end of `UnserializeTransaction`: witnesses if flagged, and no other flags. -/
def readWitnesses (allowWitness : Bool) (flags : UInt8) (vin : List TxIn) : Decoder (List TxIn) :=
  if flags &&& 1 ≠ 0 ∧ allowWitness then do
    let ws ← (readWitness MAX_SIZE MAX_SIZE).times vin.length
    Decoder.require (ws.any (fun w => !w.isEmpty))
    Decoder.require (flags ^^^ 1 = 0)
    pure (attach vin ws)
  else do
    Decoder.require (flags = 0)
    pure vin

/-- `UnserializeTransaction` in Core's `primitives/transaction.h`. -/
def coreDecode (p : SerParams) : Decoder Tx := do
  let version ← readU32
  let (flags, numInputs) ← readFlagsAndInputCount p.allowWitness
  Decoder.require (numInputs ≤ MAX_INPUTS)
  Decoder.require (¬ (numInputs = 0 ∧ p.rejectEmpty))
  let vin ← (readTxIn MAX_SIZE).times numInputs
  let numOutputs ← readOutputCount p.allowWitness flags numInputs
  Decoder.require (numOutputs ≤ MAX_OUTPUTS)
  Decoder.require (¬ (numOutputs = 0 ∧ p.rejectEmpty))
  let vout ← (readTxOut MAX_SIZE).times numOutputs
  let vin ← readWitnesses p.allowWitness flags vin
  let lockTime ← readU32
  pure { version, vin, vout, lockTime }

/-! ## Checks that need no context -/

def OutPoint.isNull (o : OutPoint) : Bool := o.txid = List.replicate 32 0 ∧ o.vout = 0xffffffff

/-- `IsCoinBase` in Core and `is_coinbase` in rust-bitcoin. -/
def Tx.isCoinbase (t : Tx) : Bool :=
  match t.vin with
  | [i] => i.prevout.isNull
  | _ => false

def Tx.outputSum (t : Tx) : Nat := (t.vout.map (·.value.toNat)).sum

def Tx.coinbaseScriptOk (t : Tx) : Bool :=
  t.vin.all (fun i => 2 ≤ i.scriptSig.length ∧ i.scriptSig.length ≤ 100)

/-- No outpoint appears twice. -/
def distinct : List OutPoint → Bool
  | [] => true
  | o :: os => !os.contains o && distinct os

theorem distinct_iff (os : List OutPoint) : distinct os = true ↔ os.Nodup := by
  induction os with
  | nil => simp [distinct]
  | cons o os ih => simp [distinct, ih, List.nodup_cons]

/-- `CheckTransaction` in Core's `consensus/tx_check.cpp`.

Core checks the running sum of the outputs after each one. All terms being non-negative, that is the
same as checking the total. -/
def checkTransaction (t : Tx) : Bool :=
  t.vin ≠ [] ∧ t.vout ≠ [] ∧ (encodeBasic t).length * 4 ≤ MAX_BLOCK_WEIGHT ∧
  t.outputSum ≤ MAX_MONEY ∧ distinct (t.vin.map (·.prevout)) ∧
  if t.isCoinbase then t.coinbaseScriptOk else t.vin.all (fun i => !i.prevout.isNull)

/-- The weight BIP 141 defines. -/
def Tx.weight (t : Tx) : Nat := 3 * (encodeBasic t).length + (encode t).length

/-! ## rust-bitcoin -/

/-- rust-bitcoin's encoder uses the extended encoding for transactions without inputs too. -/
def rustEncode (t : Tx) : Bytes := if t.vin = [] then encodeExtended t else encode t

/-- `transaction_weight` in rust-bitcoin's `primitives/src/transaction.rs`. -/
def rustWeight (t : Tx) : Nat := 3 * (encodeBasic t).length + (rustEncode t).length

/-- What `TransactionDecoder::end` checks once everything is read. -/
def rustChecks (t : Tx) : Bool :=
  t.vout ≠ [] ∧ rustWeight t ≤ MAX_BLOCK_WEIGHT ∧
  (1 < t.vin.length → t.vin.all (fun i => !i.prevout.isNull)) ∧
  (t.isCoinbase → t.coinbaseScriptOk) ∧
  distinct (t.vin.map (·.prevout)) ∧ t.outputSum ≤ MAX_MONEY

/-- `AmountDecoder` rejects amounts above `MAX_MONEY`. -/
def readRustTxOut : Decoder TxOut := do
  let o ← readTxOut RUST_MAX
  Decoder.require (o.value.toNat ≤ MAX_MONEY)
  pure o

def readRustWitness : Decoder (List Bytes) := do
  let w ← readWitness RUST_MAX RUST_MAX
  Decoder.require ((encodeWitness w).length ≤ RUST_MAX)
  pure w

/-- The inputs, outputs and witnesses that follow the flag in `TransactionDecoder::push_bytes`. -/
def readRustExtended : Decoder (List TxIn × List TxOut) := do
  let flag ← readByte
  Decoder.require (flag = 1)
  let vin ← readVec RUST_MAX (readTxIn RUST_MAX)
  let vout ← readVec RUST_MAX readRustTxOut
  if vin = [] then pure (vin, vout)
  else do
    let ws ← readRustWitness.times vin.length
    Decoder.require (ws.any (fun w => !w.isEmpty))
    pure (attach vin ws, vout)

/-- `TransactionDecoder` in rust-bitcoin's `primitives/src/transaction.rs`. -/
def rustDecode : Decoder Tx := do
  let version ← readU32
  let vin ← readVec RUST_MAX (readTxIn RUST_MAX)
  let (vin, vout) ←
    (if vin = [] then readRustExtended
    else do
      let vout ← readVec RUST_MAX readRustTxOut
      pure (vin, vout) : Decoder (List TxIn × List TxOut))
  let lockTime ← readU32
  let t : Tx := { version, vin, vout, lockTime }
  Decoder.require (rustChecks t)
  pure t

end TxEncoding
