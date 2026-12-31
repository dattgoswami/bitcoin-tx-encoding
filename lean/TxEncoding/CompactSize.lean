import TxEncoding.Codec

/-!
# CompactSize

The variable-length integer in front of every vector, script and witness item.
-/

namespace TxEncoding

/-- The CompactSize encoding of `n`, for `n < 2 ^ 64`. -/
def compactSize (n : Nat) : Bytes :=
  if n < 253 then [UInt8.ofNat n]
  else if n ≤ 0xffff then 253 :: leBytes 2 n
  else if n ≤ 0xffffffff then 254 :: leBytes 4 n
  else 255 :: leBytes 8 n

/-- Read an `n`-byte payload, which must be too large for a shorter encoding. -/
def readPayload (n min : Nat) : Decoder Nat := do
  let v ← readLE n
  Decoder.require (min ≤ v)
  pure v

def readAfterFirst (first : UInt8) : Decoder Nat :=
  if first < 253 then pure first.toNat
  else if first = 253 then readPayload 2 253
  else if first = 254 then readPayload 4 0x10000
  else readPayload 8 0x100000000

/-- Read a CompactSize that is at most `max`, rejecting encodings longer than necessary.

Follows Bitcoin Core's `ReadCompactSize`, where `max` is `MAX_SIZE`, and rust-bitcoin's
`CompactSizeDecoder`, where `max` is its limit. -/
def readCompactSize (max : Nat) : Decoder Nat := do
  let first ← readByte
  let n ← readAfterFirst first
  Decoder.require (n ≤ max)
  pure n

theorem readPayload_eq (n min : Nat) (b : Bytes) (v : Nat) (r : Bytes) :
    readPayload n min b = some (v, r) ↔ (min ≤ v ∧ v < 256 ^ n) ∧ b = leBytes n v ++ r := by
  simp only [readPayload, Decoder.bind_eq, Decoder.require_eq, Decoder.pure_eq]
  constructor
  · rintro ⟨k, b1, h, -, b2, ⟨hmin, rfl⟩, rfl, rfl⟩
    obtain ⟨hlt, rfl⟩ := (readLE_exact n _ _ _).1 h
    exact ⟨⟨hmin, hlt⟩, rfl⟩
  · rintro ⟨⟨hmin, hlt⟩, rfl⟩
    exact ⟨v, r, (readLE_exact n _ _ _).2 ⟨hlt, rfl⟩, (), r, ⟨hmin, rfl⟩, rfl, rfl⟩

theorem readCompactSize_exact {max : Nat} (hmax : max < 2 ^ 64) :
    Exact compactSize (readCompactSize max) (fun n => n ≤ max) := by
  intro b n r
  simp only [readCompactSize, Decoder.bind_eq, Decoder.pure_eq, Decoder.require_eq, readByte_eq]
  constructor
  · rintro ⟨x, b1, rfl, m, b2, hm, -, b3, ⟨hle, rfl⟩, rfl, rfl⟩
    refine ⟨hle, ?_⟩
    unfold readAfterFirst at hm
    split at hm
    · rename_i h
      have : x.toNat < 253 := UInt8.lt_iff_toNat_lt.1 h
      obtain ⟨rfl, rfl⟩ := (Decoder.pure_eq _ _ _ _).1 hm
      simp [compactSize, this]
    split at hm
    · obtain ⟨⟨h1, h2⟩, rfl⟩ := (readPayload_eq _ _ _ _ _).1 hm
      subst_vars
      rw [compactSize, ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
    split at hm
    · obtain ⟨⟨h1, h2⟩, rfl⟩ := (readPayload_eq _ _ _ _ _).1 hm
      subst_vars
      rw [compactSize, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
    · rename_i h1 h2 h3
      obtain ⟨⟨h4, h5⟩, rfl⟩ := (readPayload_eq _ _ _ _ _).1 hm
      have : x = 255 := by
        have := x.toNat_lt
        rw [UInt8.lt_iff_toNat_lt] at h1
        rw [← UInt8.toNat_inj] at h2 h3 ⊢
        simp at h1 h2 h3 ⊢
        omega
      subst this
      rw [compactSize, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
  · rintro ⟨hle, rfl⟩
    suffices ∃ x b1, compactSize n ++ r = x :: b1 ∧ readAfterFirst x b1 = some (n, r) by
      obtain ⟨x, b1, h1, h2⟩ := this
      exact ⟨x, b1, h1, n, r, h2, (), r, ⟨hle, rfl⟩, rfl, rfl⟩
    unfold compactSize
    split
    · rename_i h
      have hn : (UInt8.ofNat n).toNat = n := by simp; omega
      refine ⟨_, _, rfl, ?_⟩
      rw [readAfterFirst, ite_eq_left (by rw [UInt8.lt_iff_toNat_lt, hn]; exact h)]
      simp [hn]
    split
    · refine ⟨_, _, rfl, ?_⟩
      rw [readAfterFirst, ite_eq_right (by decide), ite_eq_left rfl]
      exact (readPayload_eq _ _ _ _ _).2 ⟨by omega, rfl⟩
    split
    · refine ⟨_, _, rfl, ?_⟩
      rw [readAfterFirst, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
      exact (readPayload_eq _ _ _ _ _).2 ⟨by omega, rfl⟩
    · refine ⟨_, _, rfl, ?_⟩
      rw [readAfterFirst, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
      exact (readPayload_eq _ _ _ _ _).2 ⟨by omega, rfl⟩

theorem compactSize_length_pos (n : Nat) : 1 ≤ (compactSize n).length := by
  unfold compactSize; split <;> (try split) <;> (try split) <;> simp

theorem compactSize_zero : compactSize 0 = [0] := by decide

theorem compactSize_ne_zero {n : Nat} (h : 0 < n) : ∃ x xs, compactSize n = x :: xs ∧ x ≠ 0 := by
  unfold compactSize
  split
  · refine ⟨_, _, rfl, ?_⟩
    intro h0
    have := congrArg UInt8.toNat h0
    simp at this
    omega
  · split
    · exact ⟨_, _, rfl, by decide⟩
    · split <;> exact ⟨_, _, rfl, by decide⟩

/-- A CompactSize-prefixed byte string of at most `max` bytes. -/
def readVarBytes (max : Nat) : Decoder Bytes := do
  let n ← readCompactSize max
  Decoder.take n

def varBytes (b : Bytes) : Bytes := compactSize b.length ++ b

theorem readVarBytes_exact {max : Nat} (hmax : max < 2 ^ 64) :
    Exact varBytes (readVarBytes max) (fun a => a.length ≤ max) := by
  intro b a r
  simp only [readVarBytes, Decoder.bind_eq, varBytes]
  constructor
  · rintro ⟨n, b', h1, h2⟩
    obtain ⟨hn, rfl⟩ := (readCompactSize_exact hmax _ _ _).1 h1
    obtain ⟨rfl, rfl⟩ := (Exact.take _ _ _ _).1 h2
    simp [hn]
  · rintro ⟨h, rfl⟩
    exact ⟨a.length, a ++ r, (readCompactSize_exact hmax _ _ _).2 ⟨h, by simp⟩,
      (Exact.take _ _ _ _).2 ⟨rfl, rfl⟩⟩

/-- A CompactSize-prefixed vector of at most `max` elements. -/
def readVec (max : Nat) (d : Decoder α) : Decoder (List α) := do
  let n ← readCompactSize max
  d.times n

def vec (enc : α → Bytes) (xs : List α) : Bytes := compactSize xs.length ++ xs.flatMap enc

theorem readVec_exact {max : Nat} (hmax : max < 2 ^ 64) {enc : α → Bytes} {d : Decoder α}
    {P : α → Prop} (h : Exact enc d P) :
    Exact (vec enc) (readVec max d) (fun xs => xs.length ≤ max ∧ ∀ x ∈ xs, P x) := by
  intro b xs r
  simp only [readVec, Decoder.bind_eq, vec]
  constructor
  · rintro ⟨n, b', h1, h2⟩
    obtain ⟨hn, rfl⟩ := (readCompactSize_exact hmax _ _ _).1 h1
    obtain ⟨⟨rfl, hxs⟩, rfl⟩ := (h.times _ _ _ _).1 h2
    exact ⟨⟨hn, hxs⟩, by simp⟩
  · rintro ⟨⟨hn, hxs⟩, rfl⟩
    exact ⟨xs.length, xs.flatMap enc ++ r, (readCompactSize_exact hmax _ _ _).2 ⟨hn, by simp⟩,
      (h.times _ _ _ _).2 ⟨⟨rfl, hxs⟩, rfl⟩⟩

end TxEncoding
