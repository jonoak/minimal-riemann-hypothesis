import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
# The strong probable prime test

`Strong n a` is the strong test as a statement in `ZMod n`, and `strongTest n a` is a computable
version on natural numbers that uses repeated squaring. The two agree for `n > 2`. Every odd prime
passes the strong test to every base it does not divide, so it passes `millerTest n B` for every
`B`.
-/

namespace MillerPrimality

/-- `n` passes the strong test to the base `a`. -/
def Strong (n : ℕ) (a : ZMod n) : Prop :=
  a ^ ((n - 1) / 2 ^ padicValNat 2 (n - 1)) = 1 ∨
    ∃ r < padicValNat 2 (n - 1), a ^ (2 ^ r * ((n - 1) / 2 ^ padicValNat 2 (n - 1))) = -1

/-- Repeated squaring: `powModAux n fuel a e` is `a ^ e % n` whenever `e ≤ fuel`. -/
def powModAux (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % n
  | fuel + 1, a, e =>
    if e = 0 then 1 % n
    else if e % 2 = 1 then a * powModAux n fuel (a * a % n) (e / 2) % n
    else powModAux n fuel (a * a % n) (e / 2)

/-- `a ^ e % n` by repeated squaring. -/
def powMod (n a e : ℕ) : ℕ := powModAux n e (a % n) e

/-- Does one of the first `s` terms of `x, x ^ 2, x ^ 4, ...` equal `n - 1` modulo `n`? -/
def squareLoop (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | s + 1, x => x == n - 1 || squareLoop n s (x * x % n)

/-- The strong test on natural numbers: one modular power, then at most `s` squarings. -/
def strongTest (n a : ℕ) : Bool :=
  let s := padicValNat 2 (n - 1)
  let x := powMod n a ((n - 1) / 2 ^ s)
  x == 1 || squareLoop n s x

/-- The strong test for every base `2 ≤ a ≤ min B (n - 1)`. -/
def millerTest (n B : ℕ) : Bool :=
  (List.range (min B (n - 1) + 1)).all fun a => decide (a < 2) || strongTest n a

theorem powModAux_eq (n : ℕ) : ∀ fuel a e, e ≤ fuel → powModAux n fuel a e = a ^ e % n
  | 0, a, e, h => by simp [powModAux, Nat.le_zero.1 h]
  | fuel + 1, a, e, h => by
    have ih := powModAux_eq n fuel (a * a % n) (e / 2) (by omega)
    have sq : (a * a % n) ^ (e / 2) % n = a ^ (2 * (e / 2)) % n := by
      rw [← Nat.pow_mod, pow_mul, pow_two]
    rw [powModAux, ih, sq]
    split_ifs with h0 h1
    · simp [h0]
    · rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ']
      congr 2
      omega
    · congr 2
      omega

theorem powMod_eq (n a e : ℕ) : powMod n a e = a ^ e % n := by
  rw [powMod, powModAux_eq n e _ e le_rfl, ← Nat.pow_mod]

theorem natCast_eq_neg_one_iff {n x : ℕ} (hn : 0 < n) (hx : x < n) :
    (x : ZMod n) = -1 ↔ x = n - 1 := by
  have h : ((n - 1 : ℕ) : ZMod n) = -1 := by
    rw [Nat.cast_sub hn]
    simp
  rw [← h, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega)]

theorem squareLoop_iff {n : ℕ} (hn : 0 < n) : ∀ s x, x < n →
    (squareLoop n s x = true ↔ ∃ r < s, (x : ZMod n) ^ 2 ^ r = -1)
  | 0, x, _ => by simp [squareLoop]
  | s + 1, x, hx => by
    have ih := squareLoop_iff hn s (x * x % n) (Nat.mod_lt _ hn)
    rw [squareLoop, Bool.or_eq_true, beq_iff_eq, ih, ← natCast_eq_neg_one_iff hn hx]
    have e (r : ℕ) : ((x * x % n : ℕ) : ZMod n) ^ 2 ^ r = (x : ZMod n) ^ 2 ^ (r + 1) := by
      rw [ZMod.natCast_mod, Nat.cast_mul, ← pow_two, ← pow_mul, ← pow_succ']
    simp only [e]
    constructor
    · rintro (h | ⟨r, hr, h⟩)
      · exact ⟨0, by omega, by simpa using h⟩
      · exact ⟨r + 1, by omega, h⟩
    · rintro ⟨_ | r, hr, h⟩
      · exact Or.inl (by simpa using h)
      · exact Or.inr ⟨r, by omega, h⟩

/-- The computable test agrees with `Strong`. -/
theorem strongTest_iff {n : ℕ} (hn : 2 < n) (a : ℕ) :
    strongTest n a = true ↔ Strong n (a : ZMod n) := by
  have one (x : ℕ) : x % n = 1 ↔ (x : ZMod n) = 1 := by
    have h := ZMod.natCast_eq_natCast_iff' x 1 n
    rw [Nat.cast_one, Nat.mod_eq_of_lt (by omega : 1 < n)] at h
    exact h.symm
  simp only [strongTest, Strong, powMod_eq, Bool.or_eq_true, beq_iff_eq, one,
    squareLoop_iff (by omega : 0 < n) _ _ (Nat.mod_lt _ (by omega)), ZMod.natCast_mod,
    Nat.cast_pow, ← pow_mul, mul_comm]

/-- In a ring without zero divisors, if `y ^ 2 ^ s = 1` then `y = 1` or some earlier square in
the chain is `-1`. -/
theorem eq_one_or_exists_sq_eq_neg_one {R : Type*} [CommRing R] [NoZeroDivisors R] {y : R} :
    ∀ s : ℕ, y ^ 2 ^ s = 1 → y = 1 ∨ ∃ r < s, y ^ 2 ^ r = -1
  | 0, h => Or.inl (by simpa using h)
  | s + 1, h => by
    rw [pow_succ, pow_mul, pow_two] at h
    rcases mul_self_eq_one_iff.1 h with h | h
    · rcases eq_one_or_exists_sq_eq_neg_one s h with h | ⟨r, hr, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨r, by omega, h⟩
    · exact Or.inr ⟨s, by omega, h⟩

/-- An odd prime passes the strong test to every base it does not divide. -/
theorem strong_of_prime {n a : ℕ} (hn : n.Prime) (_hodd : Odd n) (ha : ¬n ∣ a) :
    Strong n (a : ZMod n) := by
  have := Fact.mk hn
  have h0 : (a : ZMod n) ≠ 0 := fun h => ha ((ZMod.natCast_eq_zero_iff a n).1 h)
  have h := ZMod.pow_card_sub_one_eq_one h0
  rw [← Nat.div_mul_cancel (pow_padicValNat_dvd (p := 2) (n := n - 1)), pow_mul] at h
  simpa only [Strong, ← pow_mul, mul_comm] using eq_one_or_exists_sq_eq_neg_one _ h

/-- An odd prime passes `millerTest` for every bound `B`. -/
theorem millerTest_of_prime {n : ℕ} (hn : n.Prime) (hodd : Odd n) (B : ℕ) :
    millerTest n B = true := by
  have h2 : 2 < n := by
    have := hn.two_le
    obtain ⟨k, rfl⟩ := hodd
    omega
  simp only [millerTest, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro a ha
  refine or_iff_not_imp_left.2 fun h => (strongTest_iff h2 a).2 (strong_of_prime hn hodd ?_)
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

/-- One base in range that fails the strong test makes `millerTest` fail. -/
theorem millerTest_eq_false {n B a : ℕ} (h2 : 2 ≤ a) (ha : a ≤ min B (n - 1))
    (h : ¬Strong n (a : ZMod n)) : millerTest n B = false := by
  rw [← Bool.not_eq_true]
  intro ht
  simp only [millerTest, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq] at ht
  rcases ht a (by omega) with h' | h'
  · omega
  · exact h ((strongTest_iff (by omega) a).1 h')

/-! ### Examples

`2047 = 23 * 89` passes the strong test to the base 2 and fails it to the base 3. -/

example : strongTest 2047 2 = true := by decide +kernel
example : strongTest 2047 3 = false := by decide +kernel
example : millerTest 2047 2 = true := by decide +kernel
example : millerTest 2047 3 = false := by decide +kernel
example : millerTest 561 2 = false := by decide +kernel
example : millerTest 97 96 = true := by decide +kernel

example : Strong 2047 ((2 : ℕ) : ZMod 2047) :=
  (strongTest_iff (by norm_num) 2).1 (by decide +kernel)
example : ¬Strong 2047 ((3 : ℕ) : ZMod 2047) := fun h =>
  absurd ((strongTest_iff (by norm_num) 3).2 h) (by decide +kernel)

#guard strongTest 3215031751 7 && !strongTest 3215031751 11
#guard millerTest (2 ^ 61 - 1) 100

end MillerPrimality

#print axioms MillerPrimality.strongTest_iff
#print axioms MillerPrimality.strong_of_prime
#print axioms MillerPrimality.millerTest_of_prime
#print axioms MillerPrimality.millerTest_eq_false
