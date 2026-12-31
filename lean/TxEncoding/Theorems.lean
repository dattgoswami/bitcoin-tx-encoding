import TxEncoding.RustExactness

/-!
# Results

Everything a reader needs to check is a statement in this file, in terms of the definitions in
`Codec`, `CompactSize`, `Transaction` and `Decoders`.
-/

namespace TxEncoding

/-! ## The format -/

/-- Core never accepts two encodings of one transaction: re-encoding gives back the same bytes. -/
theorem core_canonical {b r : Bytes} {t : Tx} (h : coreDecode TX_WITH_WITNESS b = some (t, r)) :
    b = encode t ++ r :=
  ((coreDecode_exact _ _ _).1 h).2

/-- Core reads back every transaction it can encode, within its limits, if it has an input. -/
theorem core_roundTrip {t : Tx} (lim : CoreLimits t) (h : t.vin ≠ []) (r : Bytes) :
    coreDecode TX_WITH_WITNESS (encode t ++ r) = some (t, r) :=
  coreDecode_exact.roundTrip ⟨lim, fun e => absurd e h⟩ r

/-- Core cannot read back a transaction with outputs but no inputs, whatever follows it. -/
theorem core_zeroInput_not_roundTrip {t : Tx} (h : t.vin = []) (h' : t.vout ≠ []) (b r : Bytes) :
    coreDecode TX_WITH_WITNESS b ≠ some (t, r) := fun e =>
  h' (((coreDecode_exact _ _ _).1 e).1.2 h)

/-- No two transactions with inputs share an encoding, and none is a prefix of another's, even if one
has witnesses and the other does not. This is what makes the wtxid commit to the transaction. -/
theorem encode_prefixFree {t t' : Tx} (lim : CoreLimits t) (lim' : CoreLimits t') (h : t.vin ≠ [])
    (h' : t'.vin ≠ []) {r r' : Bytes} (e : encode t ++ r = encode t' ++ r') : t = t' ∧ r = r' :=
  coreDecode_exact.prefixFree ⟨lim, fun h0 => absurd h0 h⟩ ⟨lim', fun h0 => absurd h0 h'⟩ e

/-- Transactions with the same basic encoding differ in witnesses at most. This is what makes the
txid commit to everything else. -/
theorem encodeBasic_injective {t t' : Tx} (lim : CoreLimits t) (lim' : CoreLimits t')
    (e : encodeBasic t = encodeBasic t') :
    { t with vin := t.vin.map strip } = { t' with vin := t'.vin.map strip } := by
  have stripped : ∀ {t : Tx}, CoreLimits t →
      CoreLimits { t with vin := t.vin.map strip } ∧
        ({ t with vin := t.vin.map strip } : Tx).hasWitness = false := fun {t} lim =>
    ⟨⟨by simpa using lim.inputs, lim.outputs, fun i hi => (ok_strip lim.txIn i hi).1, lim.txOut,
      fun i hi => by rw [strip_witness _ i hi]; exact witnessOk_nil _ _⟩,
      (hasWitness_false _).2 (strip_witness _)⟩
  have same : ∀ t : Tx, encodeBasic { t with vin := t.vin.map strip } = encodeBasic t := fun t => by
    simp [encodeBasic, vec_strip]
  exact legacyDecode_exact.injective (stripped lim) (stripped lim') (by rw [same, same, e])

/-- `TX_WITH_WITNESS_P2P` only adds that there are inputs and outputs. -/
theorem coreP2P_iff (b : Bytes) (t : Tx) (r : Bytes) :
    coreDecode TX_WITH_WITNESS_P2P b = some (t, r) ↔
      coreDecode TX_WITH_WITNESS b = some (t, r) ∧ t.vin ≠ [] ∧ t.vout ≠ [] := by
  have hin := fun n => (readTxIn_exact maxSize_lt).times n
  have hout := fun n => (readTxOut_exact maxSize_lt).times n
  simp only [coreDecode, Decoder.bind_eq, Prod.exists, Decoder.require_eq, Decoder.pure_eq]
  simp only [TX_WITH_WITNESS, TX_WITH_WITNESS_P2P]
  constructor
  · rintro ⟨version, b1, h1, f, n, b2, h2, u1, b3, ⟨hn, rfl⟩, u2, b4, ⟨hn0, rfl⟩, vin0, b5, h3, m, b6,
      h4, u3, b7, ⟨hm, rfl⟩, u4, b8, ⟨hm0, rfl⟩, vout, b9, h5, vin, b10, h6, lock, b11, h7, rfl, rfl⟩
    refine ⟨⟨version, b1, h1, f, n, b2, h2, u1, _, ⟨hn, rfl⟩, u2, _, ⟨by simp, rfl⟩, vin0, b5, h3, m, b6,
      h4, u3, _, ⟨hm, rfl⟩, u4, _, ⟨by simp, rfl⟩, vout, b9, h5, vin, b10, h6, lock, _, h7, rfl, rfl⟩, ?_, ?_⟩
    · obtain ⟨⟨rfl, hvin⟩, -⟩ := (hin _ _ _ _).1 h3
      rcases (readWitnesses_true _ _ _ _ _ (fun i hi => (hvin i hi).2)).1 h6 with
        ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> rintro rfl <;> simp at hn0
    · obtain ⟨⟨rfl, -⟩, -⟩ := (hout _ _ _ _).1 h5
      rintro rfl; simp at hm0
  · rintro ⟨⟨version, b1, h1, f, n, b2, h2, u1, b3, ⟨hn, rfl⟩, u2, b4, ⟨-, rfl⟩, vin0, b5, h3, m, b6,
      h4, u3, b7, ⟨hm, rfl⟩, u4, b8, ⟨-, rfl⟩, vout, b9, h5, vin, b10, h6, lock, b11, h7, rfl, rfl⟩, hi, ho⟩
    refine ⟨version, b1, h1, f, n, b2, h2, u1, _, ⟨hn, rfl⟩, u2, _, ⟨?_, rfl⟩, vin0, b5, h3, m, b6,
      h4, u3, _, ⟨hm, rfl⟩, u4, _, ⟨?_, rfl⟩, vout, b9, h5, vin, b10, h6, lock, _, h7, rfl, rfl⟩
    · obtain ⟨⟨rfl, hvin⟩, -⟩ := (hin _ _ _ _).1 h3
      rintro ⟨h0, -⟩
      have h0 := List.length_eq_zero_iff.1 h0
      rcases (readWitnesses_true _ _ _ _ _ (fun i hi => (hvin i hi).2)).1 h6 with
        ⟨-, rfl, -⟩ | ⟨-, h, -⟩
      · exact hi h0
      · rw [h0] at h; exact hi (List.map_eq_nil_iff.1 h)
    · obtain ⟨⟨rfl, -⟩, -⟩ := (hout _ _ _ _).1 h5
      rintro ⟨h0, -⟩
      exact ho (List.length_eq_zero_iff.1 h0)

/-! ## Sizes -/

theorem encodeBasic_length (t : Tx) : (encodeBasic t).length =
    8 + (vec encodeTxIn t.vin).length + (vec encodeTxOut t.vout).length := by
  simp [encodeBasic]; omega

theorem encodeBasic_le_encode (t : Tx) : (encodeBasic t).length ≤ (encode t).length := by
  unfold encode
  split
  · simp [encodeBasic, encodeExtended]; omega
  · exact Nat.le_refl _

theorem encode_eq_rustEncode {t : Tx} (h : t.vin ≠ []) : rustEncode t = encode t :=
  ite_eq_right h

theorem weight_eq_rustWeight {t : Tx} (h : t.vin ≠ []) : rustWeight t = t.weight := by
  rw [rustWeight, encode_eq_rustEncode h, Tx.weight]

theorem encodeTxIn_le {t : Tx} {i : TxIn} (h : i ∈ t.vin) :
    (encodeTxIn i).length ≤ (encodeBasic t).length := by
  have := flatMap_length_mem (enc := encodeTxIn) h
  rw [encodeBasic_length, vec, List.length_append]; omega

theorem encodeTxOut_le {t : Tx} {o : TxOut} (h : o ∈ t.vout) :
    (encodeTxOut o).length ≤ (encodeBasic t).length := by
  have := flatMap_length_mem (enc := encodeTxOut) h
  rw [encodeBasic_length, vec, vec, List.length_append, List.length_append]; omega

theorem encodeWitness_le {t : Tx} {i : TxIn} (h : i ∈ t.vin) (hw : i.witness ≠ []) :
    (encodeWitness i.witness).length ≤ (encode t).length := by
  have := flatMap_length_mem (enc := fun i => encodeWitness i.witness) h
  have ht : t.hasWitness = true := (hasWitness_iff t).2 ⟨i, h, hw⟩
  rw [encode, ht, ite_eq_left rfl, encodeExtended]
  simp only [List.length_append]; omega

theorem witness_lengths (w : List Bytes) :
    w.length ≤ (encodeWitness w).length ∧ ∀ x ∈ w, x.length ≤ (encodeWitness w).length := by
  constructor
  · have := flatMap_length_ge (enc := varBytes) (k := 1) w
      (fun x _ => by have := varBytes_length x; omega)
    simp only [encodeWitness, vec, List.length_append]; omega
  · intro x hx
    have := flatMap_length_mem (enc := varBytes) hx
    have := varBytes_length x
    simp only [encodeWitness, vec, List.length_append]; omega

/-! ## Agreement of the two implementations -/

/-- For a transaction with inputs, rust-bitcoin's checks are Core's `CheckTransaction` together with
the block weight limit. -/
theorem rustChecks_iff {t : Tx} (h : t.vin ≠ []) :
    rustChecks t = true ↔ checkTransaction t = true ∧ t.weight ≤ MAX_BLOCK_WEIGHT := by
  have hle := encodeBasic_le_encode t
  have hcb : t.isCoinbase = true → t.vin.length = 1 := by
    unfold Tx.isCoinbase; split <;> simp_all
  have hone : t.isCoinbase = false → t.vin.length = 1 →
      t.vin.all (fun i => !i.prevout.isNull) = true := by
    unfold Tx.isCoinbase
    split
    · rename_i i e; simp [e]
    · rename_i hne
      intro _ hl
      obtain ⟨i, hi⟩ := List.length_eq_one_iff.1 hl
      exact absurd hi (hne i)
  have hpos : 0 < t.vin.length := List.length_pos_iff.2 h
  simp only [rustChecks, checkTransaction, weight_eq_rustWeight h, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨h, h1, by simp only [Tx.weight] at h2; omega, h6, h5, ?_⟩, h2⟩
    cases hc : t.isCoinbase with
    | true => simpa using h4 hc
    | false =>
      by_cases hl : 1 < t.vin.length
      · simpa using h3 hl
      · simpa using hone hc (by omega)
  · rintro ⟨⟨-, h1, -, h6, h5, h7⟩, h2⟩
    refine ⟨h1, h2, fun hl => ?_, fun hc => ?_, h5, h6⟩
    · cases hc : t.isCoinbase with
      | true => have := hcb hc; omega
      | false => simpa [hc] using h7
    · simpa [hc] using h7

theorem coreLimits_of_weight {t : Tx} (htx : ∀ i ∈ t.vin, i.prevout.txid.length = 32)
    (hw : t.weight ≤ MAX_BLOCK_WEIGHT) : CoreLimits t := by
  have hle := encodeBasic_le_encode t
  have hb := encodeBasic_length t
  have hin := flatMap_length_ge (enc := encodeTxIn) (k := 41) t.vin
    (fun i hi => by have := encodeTxIn_length (htx i hi); omega)
  have hout := flatMap_length_ge (enc := encodeTxOut) (k := 9) t.vout
    (fun o _ => by have := encodeTxOut_length o; omega)
  have c1 := compactSize_length_pos t.vin.length
  have c2 := compactSize_length_pos t.vout.length
  simp only [vec, List.length_append] at hb
  simp only [Tx.weight, MAX_BLOCK_WEIGHT] at hw
  refine ⟨?_, ?_, fun i hi => ⟨htx i hi, ?_⟩, fun o ho => ?_, fun i hi => ?_⟩
  · have : MAX_INPUTS = 24390 := by decide
    omega
  · have : MAX_OUTPUTS = 111111 := by decide
    omega
  · have h1 := encodeTxIn_le hi
    have h2 := encodeTxIn_length (htx i hi)
    simp only [MAX_SIZE]; omega
  · have h1 := encodeTxOut_le ho
    have h2 := encodeTxOut_length o
    simp only [MAX_SIZE]; omega
  · by_cases hne : i.witness = []
    · rw [hne]; exact witnessOk_nil _ _
    · have h1 := encodeWitness_le hi hne
      obtain ⟨h2, h3⟩ := witness_lengths i.witness
      exact ⟨by simp only [MAX_SIZE]; omega, fun x hx => by have := h3 x hx; simp only [MAX_SIZE]; omega⟩

theorem mem_le_sum {xs : List Nat} {x : Nat} (h : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

theorem rustLimits_of_weight {t : Tx} (htx : ∀ i ∈ t.vin, i.prevout.txid.length = 32)
    (hw : t.weight ≤ MAX_BLOCK_WEIGHT) (hsum : t.outputSum ≤ MAX_MONEY) : RustLimits t := by
  have lim := coreLimits_of_weight htx hw
  have hle := encodeBasic_le_encode t
  have hi1 : MAX_INPUTS ≤ RUST_MAX := by decide
  have ho1 : MAX_OUTPUTS ≤ RUST_MAX := by decide
  simp only [Tx.weight, MAX_BLOCK_WEIGHT] at hw
  refine ⟨Nat.le_trans lim.inputs hi1, Nat.le_trans lim.outputs ho1, fun i hi => ⟨htx i hi, ?_⟩,
    fun o ho => ⟨?_, ?_⟩, fun i hi => ?_⟩
  · have h1 := encodeTxIn_le hi
    have h2 := encodeTxIn_length (htx i hi)
    simp only [RUST_MAX]; omega
  · have h1 := encodeTxOut_le ho
    have h2 := encodeTxOut_length o
    simp only [RUST_MAX]; omega
  · exact Nat.le_trans (mem_le_sum (List.mem_map_of_mem (f := fun o => o.value.toNat) ho)) hsum
  · by_cases hne : i.witness = []
    · rw [hne]; exact ⟨witnessOk_nil _ _, by decide⟩
    · have h1 := encodeWitness_le hi hne
      obtain ⟨h2, h3⟩ := witness_lengths i.witness
      exact ⟨⟨by simp only [RUST_MAX]; omega,
        fun x hx => by have := h3 x hx; simp only [RUST_MAX]; omega⟩, by simp only [RUST_MAX]; omega⟩

/-- **Where rust-bitcoin and Core agree.** On transactions with inputs, rust-bitcoin accepts what
Core accepts and `CheckTransaction` passes, up to the block weight limit. -/
theorem rust_iff_core {t : Tx} (h : t.vin ≠ []) (b r : Bytes) :
    rustDecode b = some (t, r) ↔
      coreDecode TX_WITH_WITNESS b = some (t, r) ∧ checkTransaction t = true ∧
        t.weight ≤ MAX_BLOCK_WEIGHT := by
  rw [rustDecode_exact b t r, coreDecode_exact b t r]
  show (RustLimits t ∧ rustChecks t = true) ∧ b = rustEncode t ++ r ↔
    ((CoreLimits t ∧ (t.vin = [] → t.vout = [])) ∧ b = encode t ++ r) ∧ _
  rw [encode_eq_rustEncode h, rustChecks_iff h]
  constructor
  · rintro ⟨⟨lim, hc⟩, rfl⟩
    exact ⟨⟨⟨coreLimits_of_weight (fun i hi => (lim.txIn i hi).1) hc.2, fun e => absurd e h⟩, rfl⟩, hc⟩
  · rintro ⟨⟨⟨lim, -⟩, rfl⟩, hc⟩
    refine ⟨⟨rustLimits_of_weight (fun i hi => (lim.txIn i hi).1) hc.2 ?_, hc⟩, rfl⟩
    have := hc.1
    simp only [checkTransaction, decide_eq_true_eq] at this
    exact this.2.2.2.1

/-- **Where they do not.** Core rejects every transaction without inputs that rust-bitcoin accepts. -/
theorem rust_zeroInput_core_rejects {t : Tx} (h : t.vin = []) {b r : Bytes}
    (hr : rustDecode b = some (t, r)) : coreDecode TX_WITH_WITNESS b = none := by
  obtain ⟨-, rfl⟩ := (rustDecode_exact _ _ _).1 hr
  cases hc : coreDecode TX_WITH_WITNESS (rustEncode t ++ r) with
  | none => rfl
  | some p =>
    exfalso
    obtain ⟨t', r'⟩ := p
    obtain ⟨⟨-, hempty⟩, e⟩ := (coreDecode_exact _ _ _).1 hc
    have hz : vec encodeTxIn [] = [0] := by simp [vec, compactSize_zero]
    rw [rustEncode, ite_eq_left h, encodeExtended, h, hz] at e
    have split4 : ∀ {v v' : UInt32} {x y : Bytes}, u32 v ++ x = u32 v' ++ y → x = y :=
      fun e => (List.append_inj e (by simp)).2
    unfold encode at e
    split at e
    · rename_i hw
      have hne := ne_nil_of_hasWitness hw
      simp only [encodeExtended, List.append_assoc] at e
      have e := split4 e
      simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at e
      obtain ⟨x, xs, hx, hx0⟩ := compactSize_ne_zero (List.length_pos_iff.2 hne)
      have hv : vec encodeTxIn t'.vin = x :: (xs ++ t'.vin.flatMap encodeTxIn) := by
        rw [vec, hx]; rfl
      rw [hv] at e
      simp only [List.cons_append, List.cons.injEq] at e
      exact hx0 e.1.symm
    · simp only [encodeBasic, List.append_assoc] at e
      have e := split4 e
      by_cases hne : t'.vin = []
      · rw [hne, hempty hne, hz, show vec encodeTxOut [] = [0] by simp [vec, compactSize_zero]] at e
        simp at e
      · obtain ⟨x, xs, hx, hx0⟩ := compactSize_ne_zero (List.length_pos_iff.2 hne)
        have hv : vec encodeTxIn t'.vin = x :: (xs ++ t'.vin.flatMap encodeTxIn) := by
          rw [vec, hx]; rfl
        rw [hv] at e
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
        exact hx0 e.1.symm

/-- No input is read by both as two different transactions, or as ending in different places. -/
theorem never_differ {b r r' : Bytes} {t t' : Tx} (hc : coreDecode TX_WITH_WITNESS b = some (t, r))
    (hr : rustDecode b = some (t', r')) : t = t' ∧ r = r' := by
  by_cases h : t'.vin = []
  · rw [rust_zeroInput_core_rejects h hr] at hc; cases hc
  · rw [((rust_iff_core h _ _).1 hr).1] at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    exact ⟨hc.1.symm, hc.2.symm⟩

/-- **Nothing valid is lost.** A transaction that Core takes from a peer, that `CheckTransaction`
passes and that is not too heavy for a block is read identically by rust-bitcoin. -/
theorem consensus_agreement {b r : Bytes} {t : Tx}
    (h : coreDecode TX_WITH_WITNESS_P2P b = some (t, r)) (hc : checkTransaction t = true)
    (hw : t.weight ≤ MAX_BLOCK_WEIGHT) : rustDecode b = some (t, r) := by
  obtain ⟨h1, h2, -⟩ := (coreP2P_iff _ _ _).1 h
  exact (rust_iff_core h2 _ _).2 ⟨h1, hc, hw⟩

/-! ## Zero inputs are ambiguous -/

/-- A SegWit transaction with one input and one output. -/
def segwitReading : Tx where
  version := 2
  vin := [{
    prevout := { txid := List.replicate 7 0 ++ [47] ++ List.replicate 24 0, vout := 0 }
    scriptSig := []
    sequence := 0xffffffff
    witness := [[0x51]] }]
  vout := [{ value := 0, scriptPubKey := [0x51] }]
  lockTime := 0

/-- A transaction with no inputs, and one output of 1 satoshi with a script of 47 bytes. -/
def zeroInputReading : Tx where
  version := 2
  vin := []
  vout := [{
    value := 1
    scriptPubKey := List.replicate 29 0 ++ List.replicate 4 0xff ++
      [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0x51, 1, 1, 0x51] }]
  lockTime := 0

/-- **The two encodings overlap.** These are different transactions, one in the extended encoding and
one in the basic encoding, and they are the same bytes. Which one was meant cannot be told from the
bytes. -/
theorem encodings_overlap : encodeExtended segwitReading = encodeBasic zeroInputReading := by
  decide +kernel

theorem overlap_reads_two_ways :
    coreDecode TX_WITH_WITNESS (encodeBasic zeroInputReading) = some (segwitReading, []) ∧
    coreDecode TX_NO_WITNESS (encodeBasic zeroInputReading) = some (zeroInputReading, []) := by
  decide +kernel

/-! ## 64-byte transactions (BIP 54) -/

/-- The smallest witness-stripped transaction with an input and an output is 60 bytes. -/
theorem encodeBasic_length_ge {t : Tx} (htx : ∀ i ∈ t.vin, i.prevout.txid.length = 32)
    (hi : t.vin ≠ []) (ho : t.vout ≠ []) : 60 ≤ (encodeBasic t).length := by
  have hb := encodeBasic_length t
  have hin := flatMap_length_ge (enc := encodeTxIn) (k := 41) t.vin
    (fun i hi => by have := encodeTxIn_length (htx i hi); omega)
  have hout := flatMap_length_ge (enc := encodeTxOut) (k := 9) t.vout
    (fun o _ => by have := encodeTxOut_length o; omega)
  have c1 := compactSize_length_pos t.vin.length
  have c2 := compactSize_length_pos t.vout.length
  have l1 := List.length_pos_iff.2 hi
  have l2 := List.length_pos_iff.2 ho
  simp only [vec, List.length_append] at hb
  omega

/-- A transaction whose witness-stripped size is 64 bytes, the size BIP 54 makes invalid, has one
input, one output, and exactly 4 bytes of script between them. -/
theorem size64 {t : Tx} (htx : ∀ i ∈ t.vin, i.prevout.txid.length = 32)
    (hi : t.vin ≠ []) (ho : t.vout ≠ []) (h : (encodeBasic t).length = 64) :
    ∃ i o, t.vin = [i] ∧ t.vout = [o] ∧ i.scriptSig.length + o.scriptPubKey.length = 4 := by
  have hb := encodeBasic_length t
  have hin := flatMap_length_ge (enc := encodeTxIn) (k := 41) t.vin
    (fun i hi => by have := encodeTxIn_length (htx i hi); omega)
  have hout := flatMap_length_ge (enc := encodeTxOut) (k := 9) t.vout
    (fun o _ => by have := encodeTxOut_length o; omega)
  have c1 := compactSize_length_pos t.vin.length
  have c2 := compactSize_length_pos t.vout.length
  have l1 := List.length_pos_iff.2 hi
  have l2 := List.length_pos_iff.2 ho
  simp only [vec, List.length_append] at hb
  obtain ⟨i, hvin⟩ := List.length_eq_one_iff.1 (by omega : t.vin.length = 1)
  obtain ⟨o, hvout⟩ := List.length_eq_one_iff.1 (by omega : t.vout.length = 1)
  refine ⟨i, o, hvin, hvout, ?_⟩
  have h32 := htx i (by simp [hvin])
  have hs1 := encodeTxIn_length h32
  have hs2 := encodeTxOut_length o
  rw [hvin, hvout] at hb
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_singleton] at hb
  have cs1 : (compactSize 1).length = 1 := by decide
  have small : ∀ n, n < 253 → (compactSize n).length = 1 := by
    intro n hn; simp [compactSize, hn]
  have e1 : (encodeTxIn i).length = 41 + i.scriptSig.length := by
    simp [encodeTxIn, varBytes, h32, small _ (by omega : i.scriptSig.length < 253)]; omega
  have e2 : (encodeTxOut o).length = 9 + o.scriptPubKey.length := by
    simp [encodeTxOut, varBytes, small _ (by omega : o.scriptPubKey.length < 253)]; omega
  omega

end TxEncoding
