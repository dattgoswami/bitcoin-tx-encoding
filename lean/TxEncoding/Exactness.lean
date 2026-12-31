import TxEncoding.Decoders

/-!
# What each decoder accepts
-/

namespace TxEncoding

/-- The limits Core's deserializer puts on a transaction's parts. -/
structure CoreLimits (t : Tx) : Prop where
  inputs : t.vin.length ≤ MAX_INPUTS
  outputs : t.vout.length ≤ MAX_OUTPUTS
  txIn : ∀ i ∈ t.vin, i.Ok MAX_SIZE
  txOut : ∀ o ∈ t.vout, o.scriptPubKey.length ≤ MAX_SIZE
  witness : ∀ i ∈ t.vin, WitnessOk MAX_SIZE MAX_SIZE i.witness

theorem maxInputs_le : MAX_INPUTS ≤ MAX_SIZE := by decide
theorem maxOutputs_le : MAX_OUTPUTS ≤ MAX_SIZE := by decide
theorem maxSize_lt : MAX_SIZE < 2 ^ 64 := by decide
theorem rustMax_lt : RUST_MAX < 2 ^ 64 := by decide

theorem cs_exact : Exact compactSize (readCompactSize MAX_SIZE) (fun n => n ≤ MAX_SIZE) :=
  readCompactSize_exact maxSize_lt

/-- What the first two fields can be, and the bytes they take. -/
theorem readFlags_true (b : Bytes) (f : UInt8) (n : Nat) (r : Bytes) :
    readFlagsAndInputCount true b = some ((f, n), r) ↔
      n ≤ MAX_SIZE ∧
      ((f = 0 ∧ n ≠ 0 ∧ b = compactSize n ++ r) ∨ (f = 0 ∧ n = 0 ∧ b = [0, 0] ++ r) ∨
        (f ≠ 0 ∧ b = [0, f] ++ compactSize n ++ r)) := by
  simp only [readFlagsAndInputCount, Decoder.bind_eq]
  constructor
  · rintro ⟨m, b1, h1, h2⟩
    obtain ⟨hm, rfl⟩ := (cs_exact _ _ _).1 h1
    split at h2
    · rename_i h0
      obtain ⟨rfl, -⟩ := h0
      simp only [Decoder.bind_eq, readByte_eq] at h2
      obtain ⟨g, b2, rfl, h3⟩ := h2
      split at h3
      · rename_i hg
        simp only [Decoder.bind_eq, Decoder.pure_eq, Prod.mk.injEq] at h3
        obtain ⟨k, b3, h4, ⟨rfl, rfl⟩, rfl⟩ := h3
        obtain ⟨hk, rfl⟩ := (cs_exact _ _ _).1 h4
        exact ⟨hk, .inr (.inr ⟨hg, by simp [compactSize_zero]⟩)⟩
      · rename_i hg
        simp only [Decoder.pure_eq, Prod.mk.injEq] at h3
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h3
        have hg : g = 0 := by simpa using hg
        subst hg
        exact ⟨hm, .inr (.inl ⟨rfl, rfl, by simp [compactSize_zero]⟩)⟩
    · rename_i h0
      simp only [Decoder.pure_eq, Prod.mk.injEq] at h2
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
      exact ⟨hm, .inl ⟨rfl, by simpa using h0, rfl⟩⟩
  · rintro ⟨hn, h⟩
    rcases h with ⟨rfl, h0, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨hf, rfl⟩
    · refine ⟨n, r, (cs_exact _ _ _).2 ⟨hn, rfl⟩, ?_⟩
      rw [ite_eq_right (by simp [h0])]
      simp
    · refine ⟨0, 0 :: r, (cs_exact _ _ _).2 ⟨hn, by simp [compactSize_zero]⟩, ?_⟩
      simp only [and_self, ite_true, Decoder.bind_eq, readByte_eq]
      exact ⟨0, r, rfl, by simp⟩
    · refine ⟨0, f :: (compactSize n ++ r),
        (cs_exact _ _ _).2 ⟨by decide, by simp [compactSize_zero]⟩, ?_⟩
      simp only [and_self, ite_true, Decoder.bind_eq, readByte_eq]
      refine ⟨f, _, rfl, ?_⟩
      rw [ite_eq_left hf]
      simp only [Decoder.bind_eq, Decoder.pure_eq]
      exact ⟨n, r, (cs_exact _ _ _).2 ⟨hn, rfl⟩, rfl, rfl⟩

theorem flag_cases : ∀ f : UInt8, (f &&& 1 ≠ 0 ∧ f ^^^ 1 = 0) ↔ f = 1 := by decide

theorem readWitnesses_true (f : UInt8) (vin0 : List TxIn) (b : Bytes) (vin : List TxIn)
    (r : Bytes) (h0 : ∀ i ∈ vin0, i.witness = []) :
    readWitnesses true f vin0 b = some (vin, r) ↔
      (f = 0 ∧ vin = vin0 ∧ b = r) ∨
      (f = 1 ∧ vin.map strip = vin0 ∧ (∃ i ∈ vin, i.witness ≠ []) ∧
        (∀ i ∈ vin, WitnessOk MAX_SIZE MAX_SIZE i.witness) ∧
        b = vin.flatMap (fun i => encodeWitness i.witness) ++ r) := by
  have hw := (readWitness_exact maxSize_lt maxSize_lt).times vin0.length
  unfold readWitnesses
  constructor
  · intro h
    split at h
    · rename_i hf
      simp only [Decoder.bind_eq, Decoder.require_eq, Decoder.pure_eq] at h
      obtain ⟨ws, b1, h1, -, b2, ⟨h2, rfl⟩, -, b3, ⟨h3, rfl⟩, rfl, rfl⟩ := h
      obtain ⟨⟨hl, hok⟩, rfl⟩ := (hw _ _ _).1 h1
      obtain ⟨e1, e2⟩ := strip_attach hl h0
      refine .inr ⟨(flag_cases f).1 ⟨hf.1, h3⟩, e1, ?_, ?_, ?_⟩
      · simp only [List.any_eq_true] at h2
        obtain ⟨w, hw1, hw2⟩ := h2
        rw [← e2] at hw1
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw1
        exact ⟨i, hi, by simpa using hw2⟩
      · intro i hi
        exact hok _ (by rw [← e2]; exact List.mem_map_of_mem hi)
      · rw [← flatMap_witness, e2]
    · simp only [Decoder.bind_eq, Decoder.require_eq, Decoder.pure_eq] at h
      obtain ⟨-, b1, ⟨h1, rfl⟩, rfl, rfl⟩ := h
      exact .inl ⟨h1, rfl, rfl⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, ⟨i, hi, hne⟩, hok, rfl⟩)
    · rw [ite_eq_right (by decide)]
      simp
    · rw [ite_eq_left (by decide)]
      simp only [Decoder.bind_eq, Decoder.require_eq, Decoder.pure_eq]
      refine ⟨vin.map (·.witness), r, (hw _ _ _).2 ⟨⟨by simp, ?_⟩, by rw [flatMap_witness]⟩, (), r,
        ⟨?_, rfl⟩, (), r, ⟨by decide, rfl⟩, attach_strip vin, rfl⟩
      · intro w hw
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
        exact hok i hi
      · simp only [List.any_eq_true, List.mem_map]
        exact ⟨_, ⟨i, hi, rfl⟩, by simpa using hne⟩

theorem strip_witness (vin : List TxIn) : ∀ i ∈ vin.map strip, i.witness = [] := by
  intro i hi
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
  rfl

theorem map_strip_of_nil {vin : List TxIn} (h : ∀ i ∈ vin, i.witness = []) : vin.map strip = vin := by
  induction vin with
  | nil => rfl
  | cons i is ih =>
    simp at h
    obtain ⟨p, s, q, w⟩ := i
    simp only at h
    simp [strip, h.1]
    exact ih h.2

theorem ok_strip {vin : List TxIn} {m : Nat} (h : ∀ i ∈ vin, i.Ok m) :
    ∀ i ∈ vin.map strip, i.Ok m ∧ i.witness = [] := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
  exact ⟨h j hj, rfl⟩

theorem ok_of_strip {vin : List TxIn} {m : Nat} (h : ∀ i ∈ vin.map strip, i.Ok m) :
    ∀ i ∈ vin, i.Ok m := fun i hi => h (strip i) (List.mem_map_of_mem hi)

theorem witnessOk_nil (a b : Nat) : WitnessOk a b [] := by simp [WitnessOk]

/-- **Core's witness-aware deserializer.** It accepts exactly the encodings of transactions within
its limits that do not have outputs without having inputs. -/
theorem coreDecode_exact :
    Exact encode (coreDecode TX_WITH_WITNESS)
      (fun t => CoreLimits t ∧ (t.vin = [] → t.vout = [])) := by
  have hin := fun n => (readTxIn_exact maxSize_lt).times n
  have hout := fun n => (readTxOut_exact maxSize_lt).times n
  intro b t r
  simp only [coreDecode, Decoder.bind_eq, Prod.exists, Decoder.require_eq, Decoder.pure_eq]
  simp only [TX_WITH_WITNESS]
  constructor
  · rintro ⟨version, b1, h1, f, n, b2, h2, -, b3, ⟨hn, rfl⟩, -, b4, ⟨-, rfl⟩, vin0, b5, h3, m, b6,
      h4, -, b7, ⟨hm, rfl⟩, -, b8, ⟨-, rfl⟩, vout, b9, h5, vin, b10, h6, lock, b11, h7, rfl, rfl⟩
    obtain ⟨-, rfl⟩ := (readU32_exact _ _ _).1 h1
    obtain ⟨⟨rfl, hvin⟩, rfl⟩ := (hin _ _ _ _).1 h3
    obtain ⟨⟨rfl, hvout⟩, rfl⟩ := (hout _ _ _ _).1 h5
    obtain ⟨-, rfl⟩ := (readU32_exact _ _ _).1 h7
    obtain ⟨-, h2⟩ := (readFlags_true _ _ _ _).1 h2
    rcases (readWitnesses_true _ _ _ _ _ (fun i hi => (hvin i hi).2)).1 h6 with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hex, hok, rfl⟩
    · have hbasic : (Tx.mk version vin vout lock).hasWitness = false :=
        (hasWitness_false _).2 (fun i hi => (hvin i hi).2)
      have lim : CoreLimits ⟨version, vin, vout, lock⟩ :=
        ⟨hn, hm, fun i hi => (hvin i hi).1, hvout,
          fun i hi => by rw [(hvin i hi).2]; exact witnessOk_nil _ _⟩
      rcases h2 with ⟨-, h0, rfl⟩ | ⟨-, h0, rfl⟩ | ⟨h0, -⟩
      · rw [readOutputCount, ite_eq_right (by simp [h0])] at h4
        obtain ⟨-, rfl⟩ := (cs_exact _ _ _).1 h4
        refine ⟨⟨lim, fun h => absurd (by simp at h; simp [h]) h0⟩, ?_⟩
        simp [encode, hbasic, encodeBasic, vec]
      · rw [readOutputCount, ite_eq_left (by simp [h0])] at h4
        simp only [Decoder.pure_eq] at h4
        obtain ⟨h4, rfl⟩ := h4
        have hv : vin = [] := List.length_eq_zero_iff.1 h0
        have ho : vout = [] := List.length_eq_zero_iff.1 h4.symm
        subst hv ho
        exact ⟨⟨lim, fun _ => rfl⟩, by simp [encode, hbasic, encodeBasic, vec, compactSize_zero]⟩
      · exact absurd rfl h0
    · have hwit : (Tx.mk version vin vout lock).hasWitness = true := (hasWitness_iff _).2 hex
      have hne : vin ≠ [] := ne_nil_of_hasWitness hwit
      rcases h2 with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, rfl⟩
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
      · rw [readOutputCount, ite_eq_right (by simp)] at h4
        obtain ⟨-, rfl⟩ := (cs_exact _ _ _).1 h4
        refine ⟨⟨⟨by simpa using hn, hm, ok_of_strip (fun i hi => (hvin i hi).1), hvout, hok⟩,
          fun h => absurd h hne⟩, ?_⟩
        simp [encode, hwit, encodeExtended, vec, List.flatMap_map]
  · rintro ⟨⟨lim, hempty⟩, rfl⟩
    obtain ⟨version, vin, vout, lock⟩ := t
    simp only at hempty
    have hoks := ok_strip lim.txIn
    cases hw : (Tx.mk version vin vout lock).hasWitness with
    | true =>
      have hex := (hasWitness_iff _).1 hw
      refine ⟨version, _, (readU32_exact _ _ _).2 ⟨trivial, by simp [encode, hw, encodeExtended]; rfl⟩,
        1, vin.length, _, (readFlags_true _ _ _ _).2 ⟨Nat.le_trans lim.inputs maxInputs_le,
          .inr (.inr ⟨by decide, by simp [vec]; rfl⟩)⟩, (), _, ⟨lim.inputs, rfl⟩, (), _, ⟨by simp, rfl⟩,
        vin.map strip, _, (hin _ _ _ _).2 ⟨⟨by simp, hoks⟩, by simp [List.flatMap_map]; rfl⟩,
        vout.length, _, ?_, (), _, ⟨lim.outputs, rfl⟩, (), _, ⟨by simp, rfl⟩,
        vout, _, (hout _ _ _ _).2 ⟨⟨rfl, lim.txOut⟩, rfl⟩,
        vin, _, (readWitnesses_true _ _ _ _ _ (strip_witness vin)).2
          (.inr ⟨rfl, rfl, hex, lim.witness, rfl⟩),
        lock, r, (readU32_exact _ _ _).2 ⟨trivial, rfl⟩, rfl, rfl⟩
      rw [readOutputCount, ite_eq_right (by simp)]
      exact (cs_exact _ _ _).2 ⟨Nat.le_trans lim.outputs maxOutputs_le, rfl⟩
    | false =>
      have hnil := (hasWitness_false _).1 hw
      simp only at hnil
      by_cases h0 : vin = []
      · have hv := hempty h0
        subst h0 hv
        refine ⟨version, _, (readU32_exact _ _ _).2 ⟨trivial, by simp [encode, hw, encodeBasic]; rfl⟩,
          0, 0, _, (readFlags_true _ _ _ _).2 ⟨by decide,
            .inr (.inl ⟨rfl, rfl, by simp [vec, compactSize_zero]; rfl⟩)⟩, (), _, ⟨by decide, rfl⟩, (), _,
          ⟨by simp, rfl⟩, [], _, by simp [Decoder.times]; rfl, 0, _, by simp [readOutputCount]; rfl, (), _,
          ⟨by decide, rfl⟩, (), _, ⟨by simp, rfl⟩, [], _, by simp [Decoder.times], [], _,
          (readWitnesses_true _ _ _ _ _ (by simp)).2 (.inl ⟨rfl, rfl, rfl⟩), lock, r,
          (readU32_exact _ _ _).2 ⟨trivial, rfl⟩, rfl, rfl⟩
      · have hl : vin.length ≠ 0 := fun h => h0 (List.length_eq_zero_iff.1 h)
        refine ⟨version, _, (readU32_exact _ _ _).2 ⟨trivial, by simp [encode, hw, encodeBasic]; rfl⟩,
          0, vin.length, _, (readFlags_true _ _ _ _).2 ⟨Nat.le_trans lim.inputs maxInputs_le,
            .inl ⟨rfl, hl, by simp [vec]; rfl⟩⟩, (), _, ⟨lim.inputs, rfl⟩, (), _, ⟨by simp, rfl⟩,
          vin, _, (hin _ _ _ _).2 ⟨⟨rfl, fun i hi => ⟨lim.txIn i hi, hnil i hi⟩⟩, rfl⟩,
          vout.length, _, ?_, (), _, ⟨lim.outputs, rfl⟩, (), _, ⟨by simp, rfl⟩,
          vout, _, (hout _ _ _ _).2 ⟨⟨rfl, lim.txOut⟩, rfl⟩,
          vin, _, (readWitnesses_true _ _ _ _ _ hnil).2 (.inl ⟨rfl, rfl, rfl⟩),
          lock, r, (readU32_exact _ _ _).2 ⟨trivial, rfl⟩, rfl, rfl⟩
        rw [readOutputCount, ite_eq_right (by simp [hl])]
        exact (cs_exact _ _ _).2 ⟨Nat.le_trans lim.outputs maxOutputs_le, rfl⟩

theorem readFlags_false (b : Bytes) (f : UInt8) (n : Nat) (r : Bytes) :
    readFlagsAndInputCount false b = some ((f, n), r) ↔
      f = 0 ∧ n ≤ MAX_SIZE ∧ b = compactSize n ++ r := by
  simp only [readFlagsAndInputCount, Decoder.bind_eq]
  constructor
  · rintro ⟨m, b1, h1, h2⟩
    obtain ⟨hm, rfl⟩ := (cs_exact _ _ _).1 h1
    simp only [Bool.false_eq_true, and_false, ite_false, Decoder.pure_eq, Prod.mk.injEq] at h2
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
    exact ⟨rfl, hm, rfl⟩
  · rintro ⟨rfl, hn, rfl⟩
    exact ⟨n, r, (cs_exact _ _ _).2 ⟨hn, rfl⟩, by simp⟩

theorem readWitnesses_false (f : UInt8) (vin0 : List TxIn) (b : Bytes) (vin : List TxIn)
    (r : Bytes) :
    readWitnesses false f vin0 b = some (vin, r) ↔ f = 0 ∧ vin0 = vin ∧ b = r := by
  simp only [readWitnesses, Bool.false_eq_true, and_false, ite_false, Decoder.bind_eq,
    Decoder.require_eq, Decoder.pure_eq]
  constructor
  · rintro ⟨-, b1, ⟨h, rfl⟩, rfl, rfl⟩; exact ⟨h, rfl, rfl⟩
  · rintro ⟨h, rfl, rfl⟩; exact ⟨(), b, ⟨h, rfl⟩, rfl, rfl⟩

/-- **Core's legacy deserializer.** It accepts exactly the basic encodings of transactions without
witnesses, within its limits. Transactions without inputs are no exception here. -/
theorem legacyDecode_exact :
    Exact encodeBasic (coreDecode TX_NO_WITNESS)
      (fun t => CoreLimits t ∧ t.hasWitness = false) := by
  have hin := fun n => (readTxIn_exact maxSize_lt).times n
  have hout := fun n => (readTxOut_exact maxSize_lt).times n
  intro b t r
  simp only [coreDecode, Decoder.bind_eq, Prod.exists, Decoder.require_eq, Decoder.pure_eq]
  simp only [TX_NO_WITNESS]
  constructor
  · rintro ⟨version, b1, h1, f, n, b2, h2, -, b3, ⟨hn, rfl⟩, -, b4, ⟨-, rfl⟩, vin, b5, h3, m, b6,
      h4, -, b7, ⟨hm, rfl⟩, -, b8, ⟨-, rfl⟩, vout, b9, h5, vin', b10, h6, lock, b11, h7, rfl, rfl⟩
    obtain ⟨-, rfl⟩ := (readU32_exact _ _ _).1 h1
    obtain ⟨⟨rfl, hvin⟩, rfl⟩ := (hin _ _ _ _).1 h3
    obtain ⟨⟨rfl, hvout⟩, rfl⟩ := (hout _ _ _ _).1 h5
    obtain ⟨-, rfl⟩ := (readU32_exact _ _ _).1 h7
    obtain ⟨rfl, -, rfl⟩ := (readFlags_false _ _ _ _).1 h2
    obtain ⟨-, rfl, rfl⟩ := (readWitnesses_false _ _ _ _ _).1 h6
    rw [readOutputCount, ite_eq_right (by simp)] at h4
    obtain ⟨-, rfl⟩ := (cs_exact _ _ _).1 h4
    refine ⟨⟨⟨hn, hm, fun i hi => (hvin i hi).1, hvout,
      fun i hi => by rw [(hvin i hi).2]; exact witnessOk_nil _ _⟩,
      (hasWitness_false _).2 (fun i hi => (hvin i hi).2)⟩, ?_⟩
    simp [encodeBasic, vec]
  · rintro ⟨⟨lim, hw⟩, rfl⟩
    obtain ⟨version, vin, vout, lock⟩ := t
    have hnil := (hasWitness_false _).1 hw
    simp only at hnil
    refine ⟨version, _, (readU32_exact _ _ _).2 ⟨trivial, by simp [encodeBasic]; rfl⟩,
      0, vin.length, _, (readFlags_false _ _ _ _).2 ⟨rfl, Nat.le_trans lim.inputs maxInputs_le,
        by simp [vec]; rfl⟩, (), _, ⟨lim.inputs, rfl⟩, (), _, ⟨by simp, rfl⟩,
      vin, _, (hin _ _ _ _).2 ⟨⟨rfl, fun i hi => ⟨lim.txIn i hi, hnil i hi⟩⟩, rfl⟩,
      vout.length, _, ?_, (), _, ⟨lim.outputs, rfl⟩, (), _, ⟨by simp, rfl⟩,
      vout, u32 lock ++ r, (hout _ _ _ _).2 ⟨⟨rfl, lim.txOut⟩, rfl⟩, vin, _, ?_,
      lock, r, (readU32_exact _ _ _).2 ⟨trivial, rfl⟩, rfl, rfl⟩
    · rw [readOutputCount, ite_eq_right (by simp)]
      exact (cs_exact _ _ _).2 ⟨Nat.le_trans lim.outputs maxOutputs_le, rfl⟩
    · exact (readWitnesses_false _ _ _ _ _).2 ⟨rfl, rfl, rfl⟩

end TxEncoding
