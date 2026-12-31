/-!
# Decoders and exactness

A decoder reads a value off the front of the input and returns the rest. `Exact enc dec P` is the
only property proved about any decoder here. It says that `dec` accepts the encodings of the
values satisfying `P`, and nothing else.
-/

namespace TxEncoding

abbrev Bytes := List UInt8

def Decoder (α : Type) := Bytes → Option (α × Bytes)

namespace Decoder

instance : Monad Decoder where
  pure a := fun b => some (a, b)
  bind d f := fun b =>
    match d b with
    | none => none
    | some (a, b') => f a b'

/-- Fail unless `p` holds. -/
def require (p : Prop) [Decidable p] : Decoder Unit :=
  fun b => if p then some ((), b) else none

/-- Read exactly `n` bytes. -/
def take (n : Nat) : Decoder Bytes := fun b =>
  let h := b.take n
  if h.length = n then some (h, b.drop n) else none

/-- Run `d` exactly `n` times. -/
def times (d : Decoder α) : Nat → Decoder (List α)
  | 0 => pure []
  | n + 1 => do
    let x ← d
    let xs ← times d n
    pure (x :: xs)

@[simp] theorem pure_eq (a c : α) (b r : Bytes) :
    (pure a : Decoder α) b = some (c, r) ↔ a = c ∧ b = r := by
  simp [pure]

@[simp] theorem bind_eq (d : Decoder α) (f : α → Decoder β) (b : Bytes) (c : β) (r : Bytes) :
    (d >>= f) b = some (c, r) ↔ ∃ a b', d b = some (a, b') ∧ f a b' = some (c, r) := by
  simp only [bind]
  cases h : d b with
  | none => simp
  | some p =>
    obtain ⟨a, b'⟩ := p
    constructor
    · exact fun h => ⟨a, b', rfl, h⟩
    · rintro ⟨_, _, h, h'⟩
      cases h
      exact h'

@[simp] theorem require_eq (p : Prop) {_ : Decidable p} (b r : Bytes) (u : Unit) :
    require p b = some (u, r) ↔ p ∧ b = r := by
  unfold require; split <;> simp_all

end Decoder

/-- `dec` accepts exactly the encodings under `enc` of the values satisfying `P`. -/
def Exact (enc : α → Bytes) (dec : Decoder α) (P : α → Prop) : Prop :=
  ∀ b a r, dec b = some (a, r) ↔ P a ∧ b = enc a ++ r

namespace Exact

variable {enc : α → Bytes} {dec : Decoder α} {P : α → Prop}

theorem roundTrip (h : Exact enc dec P) {a : α} (ha : P a) (r : Bytes) :
    dec (enc a ++ r) = some (a, r) :=
  (h _ _ _).2 ⟨ha, rfl⟩

/-- No valid encoding is a prefix of another, so where one ends is never in question. -/
theorem prefixFree (h : Exact enc dec P) {a a' : α} (ha : P a) (ha' : P a') {r r' : Bytes}
    (e : enc a ++ r = enc a' ++ r') : a = a' ∧ r = r' := by
  have h1 := h.roundTrip ha r
  rw [e, h.roundTrip ha' r'] at h1
  simp at h1
  exact ⟨h1.1.symm, h1.2.symm⟩

/-- Distinct valid values have distinct encodings. -/
theorem injective (h : Exact enc dec P) {a a' : α} (ha : P a) (ha' : P a')
    (e : enc a = enc a') : a = a' :=
  (h.prefixFree ha ha' (r := []) (r' := []) (by simp [e])).1

theorem take (n : Nat) : Exact id (Decoder.take n) (fun a => a.length = n) := by
  intro b a r
  simp only [Decoder.take, id]
  constructor
  · intro h
    split at h
    · rename_i hl
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hl, (List.take_append_drop n b).symm⟩
    · simp at h
  · rintro ⟨rfl, rfl⟩
    simp

theorem times (h : Exact enc dec P) (n : Nat) :
    Exact (List.flatMap enc) (Decoder.times dec n) (fun xs => xs.length = n ∧ ∀ x ∈ xs, P x) := by
  induction n with
  | zero =>
    intro b xs r
    simp only [Decoder.times, Decoder.pure_eq]
    constructor
    · rintro ⟨rfl, rfl⟩; simp
    · rintro ⟨⟨hl, -⟩, rfl⟩
      have := List.length_eq_zero_iff.1 hl
      subst this; simp
  | succ n ih =>
    intro b xs r
    simp only [Decoder.times, Decoder.bind_eq, Decoder.pure_eq]
    constructor
    · rintro ⟨x, b1, h1, ys, b2, h2, rfl, rfl⟩
      obtain ⟨hx, rfl⟩ := (h _ _ _).1 h1
      obtain ⟨⟨hl, hys⟩, rfl⟩ := (ih _ _ _).1 h2
      simp [hl, hx]
      exact hys
    · rintro ⟨⟨hl, hxs⟩, rfl⟩
      match xs, hl with
      | x :: ys, hl =>
        simp at hl hxs
        exact ⟨x, ys.flatMap enc ++ r, (h _ _ _).2 ⟨hxs.1, by simp⟩, ys, r,
          (ih _ _ _).2 ⟨⟨hl, hxs.2⟩, rfl⟩, rfl, rfl⟩

end Exact

/-! ## Little-endian integers -/

/-- The `n` low bytes of `v`, least significant first. -/
def leBytes : Nat → Nat → Bytes
  | 0, _ => []
  | n + 1, v => UInt8.ofNat v :: leBytes n (v / 256)

/-- The number whose little-endian bytes are `b`. -/
def leNat : Bytes → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leNat bs

@[simp] theorem leBytes_length (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v <;> simp_all [leBytes]

theorem leNat_leBytes (n v : Nat) (h : v < 256 ^ n) : leNat (leBytes n v) = v := by
  induction n generalizing v with
  | zero => simp at h; simp [leBytes, leNat, h]
  | succ n ih =>
    have : v / 256 < 256 ^ n := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]; rwa [Nat.pow_succ] at h
    simp [leBytes, leNat, ih _ this]
    omega

theorem leBytes_leNat (b : Bytes) : leBytes b.length (leNat b) = b := by
  induction b with
  | nil => rfl
  | cons x xs ih =>
    have hx := x.toNat_lt
    have h1 : (x.toNat + 256 * leNat xs) / 256 = leNat xs := by omega
    simp only [List.length_cons, leBytes, leNat, h1, ih, List.cons.injEq, and_true]
    apply UInt8.toNat_inj.1
    simp

theorem leNat_lt (b : Bytes) : leNat b < 256 ^ b.length := by
  induction b with
  | nil => simp [leNat]
  | cons x xs ih =>
    have := x.toNat_lt
    simp only [leNat, List.length_cons, Nat.pow_succ]
    omega

/-- Read an `n`-byte little-endian integer. -/
def readLE (n : Nat) : Decoder Nat := do
  let b ← Decoder.take n
  pure (leNat b)

theorem readLE_exact (n : Nat) : Exact (leBytes n) (readLE n) (fun v => v < 256 ^ n) := by
  intro b v r
  simp only [readLE, Decoder.bind_eq, Decoder.pure_eq]
  constructor
  · rintro ⟨a, b', h, rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := (Exact.take n _ _ _).1 h
    exact ⟨leNat_lt a, by rw [leBytes_leNat]; rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨leBytes n v, r, (Exact.take n _ _ _).2 ⟨leBytes_length n v, rfl⟩, leNat_leBytes n v h, rfl⟩

def u32 (v : UInt32) : Bytes := leBytes 4 v.toNat
def u64 (v : UInt64) : Bytes := leBytes 8 v.toNat

def readU32 : Decoder UInt32 := do
  let v ← readLE 4
  pure (UInt32.ofNat v)

def readU64 : Decoder UInt64 := do
  let v ← readLE 8
  pure (UInt64.ofNat v)

def readByte : Decoder UInt8 := fun b =>
  match b with
  | [] => none
  | x :: r => some (x, r)

theorem readU32_exact : Exact u32 readU32 (fun _ => True) := by
  intro b v r
  simp only [readU32, Decoder.bind_eq, Decoder.pure_eq, true_and]
  constructor
  · rintro ⟨a, b', h, rfl, rfl⟩
    obtain ⟨hlt, rfl⟩ := (readLE_exact 4 _ _ _).1 h
    simp only [u32]
    rw [UInt32.toNat_ofNat_of_lt' (by simpa using hlt)]
  · rintro rfl
    exact ⟨v.toNat, r, (readLE_exact 4 _ _ _).2 ⟨v.toNat_lt, rfl⟩, by simp, rfl⟩

theorem readU64_exact : Exact u64 readU64 (fun _ => True) := by
  intro b v r
  simp only [readU64, Decoder.bind_eq, Decoder.pure_eq, true_and]
  constructor
  · rintro ⟨a, b', h, rfl, rfl⟩
    obtain ⟨hlt, rfl⟩ := (readLE_exact 8 _ _ _).1 h
    simp only [u64]
    rw [UInt64.toNat_ofNat_of_lt' (by simpa using hlt)]
  · rintro rfl
    exact ⟨v.toNat, r, (readLE_exact 8 _ _ _).2 ⟨v.toNat_lt, rfl⟩, by simp, rfl⟩

@[simp] theorem readByte_eq (b : Bytes) (x : UInt8) (r : Bytes) :
    readByte b = some (x, r) ↔ b = x :: r := by
  cases b <;> simp [readByte]

@[simp] theorem u32_length (v : UInt32) : (u32 v).length = 4 := leBytes_length ..
@[simp] theorem u64_length (v : UInt64) : (u64 v).length = 8 := leBytes_length ..

end TxEncoding
