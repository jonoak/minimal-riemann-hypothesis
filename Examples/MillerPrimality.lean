import Examples.DirichletGRH
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Miller's strong-liar subgroup theorem and its link to Dirichlet L-functions

For an odd composite `n > 2` all strong probable prime bases of `n` lie in a proper subgroup of
`(ZMod n)ˣ` (Miller 1976). Hence some nonprincipal Dirichlet character mod `n` is trivial on all of
them, and its L-function has no zeros in `1 / 2 < re s` by `dirichlet_grh_ne_one`.

This file does not prove a bound on the least witness. That needs, in addition, an explicit
estimate for the least `a` with `χ a ≠ 1`.
-/

namespace MillerPrimality

/-- The exponent `s` in `n - 1 = 2 ^ s * d`. -/
def twoExp (n : ℕ) : ℕ := padicValNat 2 (n - 1)

/-- The odd part `d` in `n - 1 = 2 ^ s * d`. -/
def oddPart (n : ℕ) : ℕ := (n - 1) / 2 ^ twoExp n

/-- The strong probable prime test of `n` to the base `a`. -/
def isStrongProbablePrime (n a : ℕ) : Bool :=
  decide ((a : ZMod n) ^ oddPart n = 1 ∨
    ∃ r < twoExp n, (a : ZMod n) ^ (2 ^ r * oddPart n) = -1)

/-- The strong test for every base `a ≤ B` that is not divisible by `n`. -/
def millerTest (n B : ℕ) : Bool :=
  (List.range (B + 1)).all fun a => decide (n ∣ a) || isStrongProbablePrime n a

theorem two_pow_mul_oddPart (n : ℕ) : 2 ^ twoExp n * oddPart n = n - 1 :=
  Nat.mul_div_cancel' pow_padicValNat_dvd

theorem odd_oddPart {n : ℕ} (hn : 1 < n) : Odd (oddPart n) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro h
  refine pow_succ_padicValNat_not_dvd (p := 2) (n := n - 1) (by lia) ?_
  have := mul_dvd_mul_left (2 ^ twoExp n) h
  rwa [two_pow_mul_oddPart, ← pow_succ] at this

/-! ## Soundness -/

/-- In a domain, a `2 ^ s`-th root of unity is `1` or has some `2 ^ r`-th power equal to `-1`. -/
theorem eq_one_or_exists_pow_eq_neg_one {R : Type*} [CommRing R] [NoZeroDivisors R] {y : R} :
    ∀ {s : ℕ}, y ^ 2 ^ s = 1 → y = 1 ∨ ∃ r < s, y ^ 2 ^ r = -1
  | 0, h => .inl (by simpa using h)
  | s + 1, h => by
    rw [pow_succ, pow_mul, sq_eq_one_iff] at h
    rcases h with h | h
    · exact (eq_one_or_exists_pow_eq_neg_one h).imp_right fun ⟨r, hr, e⟩ => ⟨r, by lia, e⟩
    · exact .inr ⟨s, by lia, h⟩

/-- Every prime passes the strong test to every base it does not divide. -/
theorem isStrongProbablePrime_of_prime {n a : ℕ} (hn : n.Prime) (ha : ¬n ∣ a) :
    isStrongProbablePrime n a = true := by
  have : Fact n.Prime := ⟨hn⟩
  have h : ((a : ZMod n) ^ oddPart n) ^ 2 ^ twoExp n = 1 := by
    rw [← pow_mul, mul_comm, two_pow_mul_oddPart]
    exact ZMod.pow_card_sub_one_eq_one (mt (ZMod.natCast_eq_zero_iff a n).1 ha)
  simpa [isStrongProbablePrime, ← pow_mul, mul_comm] using eq_one_or_exists_pow_eq_neg_one h

theorem millerTest_of_prime {n : ℕ} (hn : n.Prime) (B : ℕ) : millerTest n B = true := by
  simp only [millerTest, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  exact fun a _ => or_iff_not_imp_left.2 (isStrongProbablePrime_of_prime hn)

/-! ## The proper subgroup -/

theorem neg_one_ne_one_of_odd {m : ℕ} (hm : Odd m) (h1 : 1 < m) : (-1 : ZMod m) ≠ 1 := by
  have : Fact (2 < m) := ⟨by obtain ⟨k, rfl⟩ := hm; lia⟩
  exact ZMod.neg_one_ne_one

/-- If `p ^ 2 ∣ n` then `u ^ (n - 1)` is not identically `1` on the units mod `n`. -/
theorem exists_unit_pow_pred_ne_one {n p : ℕ} [NeZero n] (hp : p.Prime) (h : p * p ∣ n) :
    ∃ u : (ZMod n)ˣ, u ^ (n - 1) ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hφ : p ∣ Fintype.card (ZMod n)ˣ := by
    rw [ZMod.card_units_eq_totient]
    refine dvd_trans ?_ (Nat.totient_dvd_of_dvd (a := p ^ 2) (by rwa [sq]))
    rw [Nat.totient_prime_pow hp two_pos]
    simp
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card p hφ
  refine ⟨u, fun e => hp.not_dvd_one ?_⟩
  have h1 : p ∣ n - 1 := hu ▸ orderOf_dvd_of_pow_eq_one e
  have h2 : p ∣ n := (dvd_mul_left p p).trans h
  have n0 := NeZero.pos n
  have := Nat.dvd_sub h2 h1
  rwa [show n - (n - 1) = 1 by lia] at this

/-- Chinese remainder step: for coprime factors, a root of `-1` can be replaced by `1` on the
second factor, so that its power is neither `1` nor `-1`. -/
theorem exists_unit_pow_ne_one_ne_neg_one {p m t : ℕ} (c : p.Coprime m) (hp : Odd p) (hm : Odd m)
    (p1 : 1 < p) (m1 : 1 < m) (v : (ZMod (p * m))ˣ) (hv : v ^ t = -1) :
    ∃ u : (ZMod (p * m))ˣ, u ^ t ≠ 1 ∧ u ^ t ≠ -1 := by
  let e := ZMod.chineseRemainder c
  have hv' : e v ^ t = -1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hv, Units.val_neg, Units.val_one, map_neg, map_one]
  have h1 : (e v).1 ^ t = -1 := congrArg Prod.fst hv'
  have hx : IsUnit (((e v).1, 1) : ZMod p × ZMod m) :=
    Prod.isUnit_iff.2 ⟨(v.isUnit.map e).map (RingHom.fst _ _), isUnit_one⟩
  have hu : IsUnit (e.symm ((e v).1, 1)) := hx.map e.symm
  have key : e ((hu.unit ^ t : (ZMod (p * m))ˣ) : ZMod (p * m)) = (-1, 1) := by
    simp [h1]
  refine ⟨hu.unit, fun h => ?_, fun h => ?_⟩ <;> rw [h] at key
  · rw [Units.val_one, map_one] at key
    exact neg_one_ne_one_of_odd hp p1 (congrArg Prod.fst key).symm
  · rw [Units.val_neg, Units.val_one, map_neg, map_one] at key
    exact neg_one_ne_one_of_odd hm m1 (congrArg Prod.snd key)

/-- A strong liar, read in the unit group. -/
theorem unit_of_isStrongProbablePrime {n : ℕ} [NeZero n] {u : (ZMod n)ˣ}
    (h : isStrongProbablePrime n u.val.val = true) :
    u ^ oddPart n = 1 ∨ ∃ r < twoExp n, u ^ (2 ^ r * oddPart n) = -1 := by
  simpa [isStrongProbablePrime, Units.ext_iff] using h

/-- **Miller's theorem**: the strong liars of an odd composite `n > 2` lie in a proper subgroup
of `(ZMod n)ˣ`. -/
theorem exists_proper_subgroup_strong_liars {n : ℕ} (hn : 2 < n) (hodd : Odd n)
    (hcomp : ¬n.Prime) :
    ∃ H : Subgroup (ZMod n)ˣ, H < ⊤ ∧
      ∀ u : (ZMod n)ˣ, isStrongProbablePrime n u.val.val = true → u ∈ H := by
  have : NeZero n := ⟨by lia⟩
  by_cases sq : ∃ p, p.Prime ∧ p * p ∣ n
  · obtain ⟨p, hp, hpn⟩ := sq
    obtain ⟨v, hv⟩ := exists_unit_pow_pred_ne_one hp hpn
    refine ⟨(powMonoidHom (n - 1)).ker, lt_top_iff_ne_top.2 fun h => hv ?_, fun u hu => ?_⟩
    · exact MonoidHom.mem_ker.1 (h ▸ Subgroup.mem_top v)
    rw [MonoidHom.mem_ker, powMonoidHom_apply, ← two_pow_mul_oddPart]
    rcases unit_of_isStrongProbablePrime hu with h | ⟨r, hr, h⟩
    · rw [mul_comm, pow_mul, h, one_pow]
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hr
      rw [show 2 ^ twoExp n * oddPart n = 2 ^ r * oddPart n * (2 * 2 ^ j) by rw [hj]; ring,
        pow_mul, h, pow_mul, neg_one_sq, one_pow]
  · -- `k` is the largest level at which `-1` is attained
    let P k := ∃ v : (ZMod n)ˣ, v ^ (2 ^ k * oddPart n) = -1
    classical
    have P0 : P 0 := ⟨-1, by simpa using (odd_oddPart (by lia : 1 < n)).neg_one_pow⟩
    let k := Nat.findGreatest P (twoExp n)
    obtain ⟨v, hv⟩ : P k := Nat.findGreatest_spec (Nat.zero_le _) P0
    let f : (ZMod n)ˣ →* (ZMod n)ˣ := powMonoidHom (2 ^ k * oddPart n)
    refine ⟨(Subgroup.zpowers (-1)).comap f, lt_top_iff_ne_top.2 fun htop => ?_, fun u hu => ?_⟩
    · obtain ⟨p, hp, m, rfl⟩ : ∃ p, p.Prime ∧ p ∣ n :=
        ⟨n.minFac, Nat.minFac_prime (by lia), n.minFac_dvd⟩
      have c : p.Coprime m :=
        (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => sq ⟨p, hp, mul_dvd_mul_left p h⟩
      obtain ⟨op, om⟩ := Nat.odd_mul.1 hodd
      have m1 : 1 < m := by
        have : m ≠ 1 := fun h => hcomp (by rwa [h, mul_one])
        have := om.pos
        lia
      obtain ⟨w, w1, w2⟩ := exists_unit_pow_ne_one_ne_neg_one c op om hp.one_lt m1 v hv
      have : w ^ (2 ^ k * oddPart (p * m)) ∈ Subgroup.zpowers (-1 : (ZMod (p * m))ˣ) :=
        show w ∈ (Subgroup.zpowers (-1)).comap f from htop ▸ Subgroup.mem_top w
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 this
      rcases Int.even_or_odd j with h | h
      · exact w1 (by rw [← hj, h.neg_one_zpow])
      · refine w2 (by rw [← hj]; obtain ⟨i, rfl⟩ := h; simp [zpow_add, zpow_mul])
    · show u ^ (2 ^ k * oddPart n) ∈ Subgroup.zpowers (-1 : (ZMod n)ˣ)
      rcases unit_of_isStrongProbablePrime hu with h | ⟨r, hr, h⟩
      · rw [mul_comm, pow_mul, h, one_pow]
        exact one_mem _
      · have rk : r ≤ k := Nat.le_findGreatest hr.le ⟨u, h⟩
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le rk
        rw [show 2 ^ k * oddPart n = 2 ^ r * oddPart n * 2 ^ j by rw [hj]; ring, pow_mul, h]
        exact pow_mem (Subgroup.mem_zpowers _) _

/-! ## The Dirichlet character -/

/-- A strong probable prime base is a unit mod `n`. -/
theorem isUnit_of_isStrongProbablePrime {n a : ℕ} (hn : 1 < n)
    (h : isStrongProbablePrime n a = true) : IsUnit (a : ZMod n) := by
  have d0 : oddPart n ≠ 0 := (odd_oddPart hn).pos.ne'
  rcases of_decide_eq_true h with h | ⟨r, -, h⟩
  · exact (isUnit_pow_iff d0).1 (h ▸ isUnit_one)
  · exact (isUnit_pow_iff (mul_ne_zero (pow_ne_zero r two_ne_zero) d0)).1 (h ▸ isUnit_one.neg)

/-- For odd composite `n > 2` there is a nonprincipal character mod `n` which is `1` on every
strong liar and whose L-function has no zeros in `1 / 2 < re s`. -/
theorem exists_nonprincipal_char_vanishing_strong_liars_grh {n : ℕ} [NeZero n] (hn : 2 < n)
    (hodd : Odd n) (hcomp : ¬n.Prime) :
    ∃ χ : DirichletCharacter ℂ n, χ ≠ 1 ∧
      (∀ u : (ZMod n)ˣ, isStrongProbablePrime n u.val.val = true → χ u = 1) ∧
      ∀ s : ℂ, 1 / 2 < s.re → DirichletCharacter.LFunction χ s ≠ 0 := by
  obtain ⟨H, hH, liar⟩ := exists_proper_subgroup_strong_liars hn hodd hcomp
  obtain ⟨g, -, hg⟩ := SetLike.exists_of_lt hH
  have g1 : (g : (ZMod n)ˣ ⧸ H) ≠ 1 := mt (QuotientGroup.eq_one_iff g).1 hg
  have : NeZero (Monoid.exponent ((ZMod n)ˣ ⧸ H)) := ⟨Monoid.exponent_ne_zero_of_finite (G := (ZMod n)ˣ ⧸ H)⟩
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ ℂ g1
  let χ : DirichletCharacter ℂ n := MulChar.ofUnitHom (φ.comp (QuotientGroup.mk' H))
  have val (u : (ZMod n)ˣ) : χ u = (φ u : ℂ) := by simp [χ]
  have χ1 : χ ≠ 1 := fun h => hφ <| Units.ext <| by
    rw [← val, h, MulChar.one_apply_coe, Units.val_one]
  refine ⟨χ, χ1, fun u hu => ?_, dirichlet_grh_ne_one χ1⟩
  rw [val, (QuotientGroup.eq_one_iff u).2 (liar u hu), map_one, Units.val_one]

/-- Any `a` with `χ a ≠ 1` is a compositeness witness, for a character as above. -/
theorem isStrongProbablePrime_eq_false_of_char_ne_one {n a : ℕ} (hn : 1 < n)
    {χ : DirichletCharacter ℂ n}
    (hχ : ∀ u : (ZMod n)ˣ, isStrongProbablePrime n u.val.val = true → χ u = 1)
    (ha : χ a ≠ 1) : isStrongProbablePrime n a = false := by
  have : NeZero n := ⟨by lia⟩
  refine Bool.eq_false_iff.2 fun h => ha ?_
  have e := (isUnit_of_isStrongProbablePrime hn h).unit_spec
  rw [← e]
  refine hχ _ ?_
  rw [e]
  simpa [isStrongProbablePrime] using h

/-- The same for the bounded test: such an `a ≤ B` not divisible by `n` makes it fail. -/
theorem millerTest_eq_false_of_char_ne_one {n a B : ℕ} (hn : 1 < n) {χ : DirichletCharacter ℂ n}
    (hχ : ∀ u : (ZMod n)ˣ, isStrongProbablePrime n u.val.val = true → χ u = 1)
    (ha : χ a ≠ 1) (hna : ¬n ∣ a) (haB : a ≤ B) : millerTest n B = false := by
  refine List.all_eq_false.2 ⟨a, List.mem_range.2 (by lia), ?_⟩
  simp [hna, isStrongProbablePrime_eq_false_of_char_ne_one hn hχ ha]

-- Primes pass; the Carmichael number 561 and the square 25 fail; 2047 fools base 2 only.
#guard millerTest 97 20
#guard !millerTest 561 2
#guard !millerTest 25 2
#guard isStrongProbablePrime 2047 2 && !isStrongProbablePrime 2047 3

#print axioms isStrongProbablePrime_of_prime
#print axioms millerTest_of_prime
#print axioms exists_proper_subgroup_strong_liars
#print axioms exists_nonprincipal_char_vanishing_strong_liars_grh
#print axioms isStrongProbablePrime_eq_false_of_char_ne_one
#print axioms millerTest_eq_false_of_char_ne_one

end MillerPrimality
