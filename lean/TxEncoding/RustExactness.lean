import TxEncoding.Exactness

/-!
# What rust-bitcoin's decoder accepts, and how that relates to Core
-/

namespace TxEncoding

/-- The limits rust-bitcoin's decoder puts on a transaction's parts. -/
structure RustLimits (t : Tx) : Prop where
  inputs : t.vin.length ≤ RUST_MAX
  outputs : t.vout.length ≤ RUST_MAX
  txIn : ∀ i ∈ t.vin, i.Ok RUST_MAX
  txOut : ∀ o ∈ t.vout, o.scriptPubKey.length ≤ RUST_MAX ∧ o.value.toNat ≤ MAX_MONEY
  witness : ∀ i ∈ t.vin, WitnessOk RUST_MAX RUST_MAX i.witness ∧
    (encodeWitness i.witness).length ≤ RUST_MAX

theorem readRustTxOut_exact : Exact encodeTxOut readRustTxOut
    (fun o => o.scriptPubKey.length ≤ RUST_MAX ∧ o.value.toNat ≤ MAX_MONEY) := by
  intro b o r
  simp only [readRustTxOut, Decoder.bind_eq, Decoder.require_eq, Decoder.pure_eq]
  constructor
  · rintro ⟨a, b1, h1, -, b2, ⟨h2, rfl⟩, rfl, rfl⟩
    obtain ⟨hs, rfl⟩ := (readTxOut_exact rustMax_lt _ _ _).1 h1
    exact ⟨⟨hs, h2⟩, rfl⟩
  · rintro ⟨⟨h1, h2⟩, rfl⟩
    exact ⟨o, r, (readTxOut_exact rustMax_lt _ _ _).2 ⟨h1, rfl⟩, (), r, ⟨h2, rfl⟩, rfl, rfl⟩

theorem readRustWitness_exact : Exact encodeWitness readRustWitness
    (fun w => WitnessOk RUST_MAX RUST_MAX w ∧ (encodeWitness w).length ≤ RUST_MAX) := by
  intro b w r
  simp only [readRustWitness, Decoder.bind_eq, Decoder.require_eq, Decoder.pure_eq]
  constructor
  · rintro ⟨a, b1, h1, -, b2, ⟨h2, rfl⟩, rfl, rfl⟩
    obtain ⟨hs, rfl⟩ := (readWitness_exact rustMax_lt rustMax_lt _ _ _).1 h1
    exact ⟨⟨hs, h2⟩, rfl⟩
  · rintro ⟨⟨h1, h2⟩, rfl⟩
    exact ⟨w, r, (readWitness_exact rustMax_lt rustMax_lt _ _ _).2 ⟨h1, rfl⟩, (), r, ⟨h2, rfl⟩,
      rfl, rfl⟩

/-- **rust-bitcoin's decoder.** It accepts exactly the output of rust-bitcoin's encoder for
transactions within its limits that pass its checks. -/
theorem rustDecode_exact :
    Exact rustEncode rustDecode (fun t => RustLimits t ∧ rustChecks t = true) := by
  have hin := readVec_exact rustMax_lt (readTxIn_exact rustMax_lt)
  have hout := readVec_exact rustMax_lt readRustTxOut_exact
  have hwit := fun n => readRustWitness_exact.times n
  intro b t r
  simp only [rustDecode, Decoder.bind_eq, Prod.exists, Decoder.require_eq, Decoder.pure_eq]
  constructor
  · rintro ⟨version, b1, h1, vin1, b2, h2, vin, vout, b3, h3, lock, b4, h4, -, b5, ⟨hc, rfl⟩, rfl, rfl⟩
    obtain ⟨-, rfl⟩ := (readU32_exact _ _ _).1 h1
    obtain ⟨⟨hn1, hvin1⟩, rfl⟩ := (hin _ _ _).1 h2
    obtain ⟨-, rfl⟩ := (readU32_exact _ _ _).1 h4
    split at h3
    · rename_i h0
      subst h0
      simp only [readRustExtended, Decoder.bind_eq, Decoder.require_eq] at h3
      obtain ⟨flag, b6, h5, -, b7, ⟨rfl, rfl⟩, vin0, b8, h6, vout', b9, h7, h8⟩ := h3
      obtain rfl := (readByte_eq _ _ _).1 h5
      obtain ⟨⟨hn, hvin⟩, rfl⟩ := (hin _ _ _).1 h6
      obtain ⟨⟨hm, hvout⟩, rfl⟩ := (hout _ _ _).1 h7
      split at h8
      · rename_i h0
        subst h0
        simp only [Decoder.pure_eq, Prod.mk.injEq] at h8
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h8
        refine ⟨⟨⟨hn, hm, by simp, hvout, by simp⟩, hc⟩, ?_⟩
        simp [rustEncode, encodeExtended, vec, compactSize_zero]
      · rename_i h0
        simp only [Decoder.bind_eq, Decoder.require_eq, Decoder.pure_eq, Prod.mk.injEq] at h8
        obtain ⟨ws, b10, h9, -, b11, ⟨hany, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := h8
        obtain ⟨⟨hl, hok⟩, rfl⟩ := (hwit _ _ _ _).1 h9
        obtain ⟨e1, e2⟩ := strip_attach hl (fun i hi => (hvin i hi).2)
        have hne : attach vin0 ws ≠ [] := by
          intro h; rw [h] at e1; exact h0 e1.symm
        have hw : (Tx.mk version (attach vin0 ws) vout' lock).hasWitness = true := by
          rw [hasWitness_iff]
          simp only [List.any_eq_true] at hany
          obtain ⟨w, hw1, hw2⟩ := hany
          rw [← e2] at hw1
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw1
          exact ⟨i, hi, by simpa using hw2⟩
        have hlen : (attach vin0 ws).length = vin0.length := by
          rw [← List.length_map (f := strip), e1]
        refine ⟨⟨⟨by simpa [hlen] using hn, hm, ok_of_strip (by rw [e1]; exact fun i hi => (hvin i hi).1),
          hvout, fun i hi => hok _ (by rw [← e2]; exact List.mem_map_of_mem hi)⟩, hc⟩, ?_⟩
        have e3 : vec encodeTxIn (attach vin0 ws) = vec encodeTxIn vin0 := by rw [← vec_strip, e1]
        have e4 := flatMap_witness (attach vin0 ws)
        rw [e2] at e4
        have e5 : vec encodeTxIn [] = [0] := by simp [vec, compactSize_zero]
        rw [rustEncode, ite_eq_right hne, encode, hw, ite_eq_left rfl, encodeExtended, ← e4]
        simp only [e3, e5, List.append_assoc]
        rfl
    · rename_i h0
      simp only [Decoder.bind_eq, Decoder.pure_eq, Prod.mk.injEq] at h3
      obtain ⟨vout', b6, h5, ⟨rfl, rfl⟩, rfl⟩ := h3
      obtain ⟨⟨hm, hvout⟩, rfl⟩ := (hout _ _ _).1 h5
      have hw : (Tx.mk version vin1 vout' lock).hasWitness = false :=
        (hasWitness_false _).2 (fun i hi => (hvin1 i hi).2)
      refine ⟨⟨⟨hn1, hm, fun i hi => (hvin1 i hi).1, hvout, fun i hi => ?_⟩, hc⟩, ?_⟩
      · rw [(hvin1 i hi).2]; exact ⟨witnessOk_nil _ _, by decide⟩
      · rw [rustEncode, ite_eq_right h0, encode, hw]
        simp [encodeBasic]
  · rintro ⟨⟨lim, hc⟩, rfl⟩
    obtain ⟨version, vin, vout, lock⟩ := t
    have hvout : vout.length ≤ RUST_MAX ∧ _ := ⟨lim.outputs, lim.txOut⟩
    by_cases h0 : vin = []
    · subst h0
      refine ⟨version, _, (readU32_exact _ _ _).2 ⟨trivial, by
          simp [rustEncode, encodeExtended]; rfl⟩, [], _, (hin _ _ _).2 ⟨by simp, by
          simp [vec, compactSize_zero]; rfl⟩, [], vout, u32 lock ++ r, ?_, lock, r,
          (readU32_exact _ _ _).2 ⟨trivial, rfl⟩, (), r, ⟨hc, rfl⟩, rfl, rfl⟩
      rw [ite_eq_left rfl]
      simp only [readRustExtended, Decoder.bind_eq, Decoder.require_eq]
      refine ⟨1, _, (readByte_eq _ _ _).2 rfl, (), _, ⟨rfl, rfl⟩, [], _, (hin _ _ _).2 ⟨by simp, by
        simp [vec, compactSize_zero]; rfl⟩, vout, _, (hout _ _ _).2 ⟨hvout, by simp [vec]; rfl⟩, ?_⟩
      simp
    · cases hw : (Tx.mk version vin vout lock).hasWitness with
      | false =>
        have hnil := (hasWitness_false _).1 hw
        simp only at hnil
        refine ⟨version, _, (readU32_exact _ _ _).2 ⟨trivial, by
            rw [rustEncode, ite_eq_right h0, encode, hw]; simp [encodeBasic]; rfl⟩, vin, _,
          (hin _ _ _).2 ⟨⟨lim.inputs, fun i hi => ⟨lim.txIn i hi, hnil i hi⟩⟩, rfl⟩, vin, vout,
          u32 lock ++ r, ?_, lock, r, (readU32_exact _ _ _).2 ⟨trivial, rfl⟩, (), r, ⟨hc, rfl⟩, rfl, rfl⟩
        rw [ite_eq_right h0]
        simp only [Decoder.bind_eq, Decoder.pure_eq]
        exact ⟨vout, _, (hout _ _ _).2 ⟨hvout, rfl⟩, rfl, rfl⟩
      | true =>
        obtain ⟨i, hi, hne⟩ := (hasWitness_iff _).1 hw
        refine ⟨version, _, (readU32_exact _ _ _).2 ⟨trivial, by
            rw [rustEncode, ite_eq_right h0, encode, hw, ite_eq_left rfl, encodeExtended]
            simp only [List.append_assoc]; rfl⟩,
          [], _, (hin _ _ _).2 ⟨by simp, by
            rw [show vec encodeTxIn [] = [0] by simp [vec, compactSize_zero]]; rfl⟩, vin, vout,
          u32 lock ++ r, ?_, lock, r, (readU32_exact _ _ _).2 ⟨trivial, rfl⟩, (), r, ⟨hc, rfl⟩, rfl, rfl⟩
        rw [ite_eq_left rfl]
        simp only [readRustExtended, Decoder.bind_eq, Decoder.require_eq]
        refine ⟨1, _, (readByte_eq _ _ _).2 rfl, (), _, ⟨rfl, rfl⟩, vin.map strip, _,
          (hin _ _ _).2 ⟨⟨by simpa using lim.inputs, ok_strip lim.txIn⟩, by rw [vec_strip]; rfl⟩, vout, _,
          (hout _ _ _).2 ⟨hvout, rfl⟩, ?_⟩
        rw [ite_eq_right (by simpa using h0)]
        simp only [Decoder.bind_eq, Decoder.require_eq, Decoder.pure_eq, Prod.mk.injEq]
        refine ⟨vin.map (·.witness), _, (hwit _ _ _ _).2 ⟨⟨by simp, ?_⟩, by rw [flatMap_witness]⟩,
          (), _, ⟨?_, rfl⟩, ⟨attach_strip vin, trivial⟩, rfl⟩
        · intro w hw
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hw
          exact lim.witness j hj
        · simp only [List.any_eq_true, List.mem_map]
          exact ⟨_, ⟨i, hi, rfl⟩, by simpa using hne⟩

end TxEncoding
