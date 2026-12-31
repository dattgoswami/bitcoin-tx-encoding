import TxEncoding.CompactSize

/-!
# The transaction encoding

The data model, the basic (BIP 144 "old") encoding, and the extended (SegWit) encoding.
-/

namespace TxEncoding

structure OutPoint where
  txid : Bytes
  vout : UInt32
deriving DecidableEq, Repr

structure TxIn where
  prevout : OutPoint
  scriptSig : Bytes
  sequence : UInt32
  witness : List Bytes := []
deriving DecidableEq, Repr

/-- `value` holds the 64 bits on the wire. Bitcoin Core reads them as a signed integer. -/
structure TxOut where
  value : UInt64
  scriptPubKey : Bytes
deriving DecidableEq, Repr

structure Tx where
  version : UInt32
  vin : List TxIn
  vout : List TxOut
  lockTime : UInt32
deriving DecidableEq, Repr

def Tx.hasWitness (t : Tx) : Bool := t.vin.any (fun i => !i.witness.isEmpty)

/-! ## Encoding -/

def encodeTxIn (i : TxIn) : Bytes :=
  i.prevout.txid ++ u32 i.prevout.vout ++ varBytes i.scriptSig ++ u32 i.sequence

def encodeTxOut (o : TxOut) : Bytes := u64 o.value ++ varBytes o.scriptPubKey

def encodeWitness (w : List Bytes) : Bytes := vec varBytes w

/-- The basic encoding. It has no witnesses, and its double-SHA256 is the txid. -/
def encodeBasic (t : Tx) : Bytes :=
  u32 t.version ++ vec encodeTxIn t.vin ++ vec encodeTxOut t.vout ++ u32 t.lockTime

/-- The extended encoding, with marker 0x00, flag 0x01 and one witness per input. -/
def encodeExtended (t : Tx) : Bytes :=
  u32 t.version ++ [0, 1] ++ vec encodeTxIn t.vin ++ vec encodeTxOut t.vout ++
    t.vin.flatMap (fun i => encodeWitness i.witness) ++ u32 t.lockTime

/-- The encoding of a transaction: extended exactly if some input has a witness. -/
def encode (t : Tx) : Bytes := if t.hasWitness then encodeExtended t else encodeBasic t

/-! ## Decoding the parts

`script` bounds script lengths, `items` the number of witness items and `item` their length. -/

def readTxIn (script : Nat) : Decoder TxIn := do
  let txid ← Decoder.take 32
  let vout ← readU32
  let scriptSig ← readVarBytes script
  let sequence ← readU32
  pure { prevout := { txid, vout }, scriptSig, sequence }

def readTxOut (script : Nat) : Decoder TxOut := do
  let value ← readU64
  let scriptPubKey ← readVarBytes script
  pure { value, scriptPubKey }

def readWitness (items item : Nat) : Decoder (List Bytes) := readVec items (readVarBytes item)

def TxIn.Ok (script : Nat) (i : TxIn) : Prop :=
  i.prevout.txid.length = 32 ∧ i.scriptSig.length ≤ script

def WitnessOk (items item : Nat) (w : List Bytes) : Prop :=
  w.length ≤ items ∧ ∀ x ∈ w, x.length ≤ item

theorem readTxIn_exact {script : Nat} (h : script < 2 ^ 64) :
    Exact encodeTxIn (readTxIn script) (fun i => i.Ok script ∧ i.witness = []) := by
  intro b i r
  simp only [readTxIn, Decoder.bind_eq, Decoder.pure_eq]
  constructor
  · rintro ⟨a1, b1, h1, a2, b2, h2, a3, b3, h3, a4, b4, h4, rfl, rfl⟩
    obtain ⟨hl, rfl⟩ := (Exact.take _ _ _ _).1 h1
    obtain ⟨-, rfl⟩ := (readU32_exact _ _ _).1 h2
    obtain ⟨hs, rfl⟩ := (readVarBytes_exact h _ _ _).1 h3
    obtain ⟨-, rfl⟩ := (readU32_exact _ _ _).1 h4
    exact ⟨⟨⟨hl, hs⟩, rfl⟩, by simp [encodeTxIn]⟩
  · rintro ⟨⟨⟨hl, hs⟩, hw⟩, rfl⟩
    obtain ⟨⟨txid, vout⟩, scriptSig, sequence, witness⟩ := i
    simp only at hl hs hw
    subst hw
    refine ⟨txid, u32 vout ++ varBytes scriptSig ++ u32 sequence ++ r,
      (Exact.take _ _ _ _).2 ⟨hl, by simp [encodeTxIn]⟩, vout, varBytes scriptSig ++ u32 sequence ++ r,
      (readU32_exact _ _ _).2 ⟨trivial, by simp⟩, scriptSig, u32 sequence ++ r,
      (readVarBytes_exact h _ _ _).2 ⟨hs, by simp⟩, sequence, r,
      (readU32_exact _ _ _).2 ⟨trivial, rfl⟩, rfl, rfl⟩

theorem readTxOut_exact {script : Nat} (h : script < 2 ^ 64) :
    Exact encodeTxOut (readTxOut script) (fun o => o.scriptPubKey.length ≤ script) := by
  intro b o r
  simp only [readTxOut, Decoder.bind_eq, Decoder.pure_eq]
  constructor
  · rintro ⟨a1, b1, h1, a2, b2, h2, rfl, rfl⟩
    obtain ⟨-, rfl⟩ := (readU64_exact _ _ _).1 h1
    obtain ⟨hs, rfl⟩ := (readVarBytes_exact h _ _ _).1 h2
    exact ⟨hs, by simp [encodeTxOut]⟩
  · rintro ⟨hs, rfl⟩
    exact ⟨o.value, varBytes o.scriptPubKey ++ r,
      (readU64_exact _ _ _).2 ⟨trivial, by simp [encodeTxOut]⟩, o.scriptPubKey, r,
      (readVarBytes_exact h _ _ _).2 ⟨hs, rfl⟩, rfl, rfl⟩

theorem readWitness_exact {items item : Nat} (h : items < 2 ^ 64) (h' : item < 2 ^ 64) :
    Exact encodeWitness (readWitness items item) (WitnessOk items item) :=
  readVec_exact h (readVarBytes_exact h')

/-! ## Attaching witnesses to inputs -/

/-- Give each input the witness at the same position. -/
def attach (vin : List TxIn) (ws : List (List Bytes)) : List TxIn :=
  List.zipWith (fun i w => { i with witness := w }) vin ws

def strip (i : TxIn) : TxIn := { i with witness := [] }

theorem attach_strip (vin : List TxIn) : attach (vin.map strip) (vin.map (·.witness)) = vin := by
  induction vin with
  | nil => rfl
  | cons i is ih => simp only [attach, List.map_cons, List.zipWith_cons_cons] at ih ⊢; rw [ih]; rfl

theorem strip_attach {vin : List TxIn} {ws : List (List Bytes)} (hl : ws.length = vin.length)
    (hw : ∀ i ∈ vin, i.witness = []) :
    (attach vin ws).map strip = vin ∧ (attach vin ws).map (·.witness) = ws := by
  induction vin generalizing ws with
  | nil => simp at hl; subst hl; exact ⟨rfl, rfl⟩
  | cons i is ih =>
    match ws, hl with
    | w :: ws, hl =>
      simp at hl hw
      obtain ⟨h1, h2⟩ := ih hl hw.2
      simp only [attach, List.zipWith_cons_cons, List.map_cons] at h1 h2 ⊢
      rw [h1, h2]
      obtain ⟨p, s, q, w'⟩ := i
      simp only at hw
      simp [strip, hw.1]

@[simp] theorem encodeTxIn_strip (i : TxIn) : encodeTxIn (strip i) = encodeTxIn i := rfl

theorem vec_strip (vin : List TxIn) : vec encodeTxIn (vin.map strip) = vec encodeTxIn vin := by
  simp [vec, List.flatMap_map]

theorem flatMap_witness (vin : List TxIn) :
    (vin.map (·.witness)).flatMap encodeWitness = vin.flatMap (fun i => encodeWitness i.witness) := by
  simp [List.flatMap_map]

theorem hasWitness_iff (t : Tx) : t.hasWitness = true ↔ ∃ i ∈ t.vin, i.witness ≠ [] := by
  simp [Tx.hasWitness]

theorem hasWitness_false (t : Tx) : t.hasWitness = false ↔ ∀ i ∈ t.vin, i.witness = [] := by
  simp [Tx.hasWitness]

theorem ne_nil_of_hasWitness {t : Tx} (h : t.hasWitness = true) : t.vin ≠ [] := by
  obtain ⟨i, hi, -⟩ := (hasWitness_iff t).1 h
  exact List.ne_nil_of_mem hi

/-! ## Sizes -/

theorem varBytes_length (b : Bytes) : b.length + 1 ≤ (varBytes b).length := by
  have := compactSize_length_pos b.length
  simp [varBytes]; omega

theorem encodeTxIn_length {i : TxIn} (h : i.prevout.txid.length = 32) :
    i.scriptSig.length + 41 ≤ (encodeTxIn i).length := by
  have := varBytes_length i.scriptSig
  simp [encodeTxIn, h]; omega

theorem encodeTxOut_length (o : TxOut) :
    o.scriptPubKey.length + 9 ≤ (encodeTxOut o).length := by
  have := varBytes_length o.scriptPubKey
  simp [encodeTxOut]; omega

theorem flatMap_length_ge {enc : α → Bytes} {k : Nat} (xs : List α)
    (h : ∀ x ∈ xs, k ≤ (enc x).length) : k * xs.length ≤ (xs.flatMap enc).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp at h
    have := ih h.2
    simp [Nat.mul_add]
    simp at this
    omega

theorem flatMap_length_mem {enc : α → Bytes} {xs : List α} {x : α} (h : x ∈ xs) :
    (enc x).length ≤ (xs.flatMap enc).length := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    simp at h
    rcases h with rfl | h
    · simp
    · have := ih h
      simp at this ⊢
      omega

end TxEncoding
