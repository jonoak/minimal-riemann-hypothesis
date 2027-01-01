import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Strong test residues lie in a proper subgroup

For an odd composite `n`, every unit `a` of `ZMod n` for which `n` passes the
strong test to base `a` lies in one fixed proper subgroup of `(ZMod n)ˣ`.
-/

namespace StrongSubgroup

/-- The subgroup of elements whose `m`-th power is `1` or `-1`. -/
def signPow (n m : ℕ) : Subgroup (ZMod n)ˣ where
  carrier := {a | a ^ m = 1 ∨ a ^ m = -1}
  one_mem' := Or.inl (one_pow m)
  mul_mem' := by
    rintro a b (ha | ha) (hb | hb) <;> simp [mul_pow, ha, hb]
  inv_mem' := by
    rintro a (ha | ha) <;> simp [inv_pow, ha]

theorem mem_signPow {n m : ℕ} {a : (ZMod n)ˣ} :
    a ∈ signPow n m ↔ a ^ m = 1 ∨ a ^ m = -1 := Iff.rfl

theorem one_ne_neg_one {u : ℕ} (hu : 2 < u) : (1 : ZMod u) ≠ -1 := by
  have : Fact (2 < u) := ⟨hu⟩
  exact (ZMod.neg_one_ne_one).symm

/-- If a square `p ^ 2` with `p > 1` divides `n`, some unit has `a ^ (n - 1) ≠ 1`. -/
theorem exists_pow_ne_one {n p : ℕ} (hn : 0 < n) (hp : 1 < p) (h : p ^ 2 ∣ n) :
    ∃ a : (ZMod n)ˣ, a ^ (n - 1) ≠ 1 := by
  obtain ⟨k, rfl⟩ := h
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  set n := p ^ 2 * k with hndef
  let x : ZMod n := ((p * k : ℕ) : ZMod n)
  have hx2 : x * x = 0 := by
    change ((p * k : ℕ) : ZMod n) * ((p * k : ℕ) : ZMod n) = 0
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact ⟨k, by rw [hndef]; ring⟩
  have hx0 : x ≠ 0 := by
    intro h0
    have h1 : n ∣ p * k := (ZMod.natCast_eq_zero_iff _ _).1 h0
    have h2 := Nat.le_of_dvd (Nat.mul_pos (by omega) hk) h1
    have h3 : 0 < p * k := Nat.mul_pos (by omega) hk
    rw [hndef] at h2
    nlinarith
  have hpow : ∀ j : ℕ, (1 + x) ^ j = 1 + j * x := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ih]
      push_cast
      linear_combination (j : ZMod n) * hx2
  refine ⟨⟨1 + x, 1 - x, by linear_combination -hx2, by linear_combination -hx2⟩, ?_⟩
  intro h
  have h' : (1 + x) ^ (n - 1) = 1 := by simpa using congrArg Units.val h
  rw [hpow, Nat.cast_sub hn, ZMod.natCast_self] at h'
  apply hx0
  push_cast at h'
  linear_combination -h'

/-- For coprime `u, v > 2`, if `-1` is an `m`-th power then `signPow` is proper. -/
theorem signPow_ne_top {u v m : ℕ} (hu : 2 < u) (hv : 2 < v) (huv : u.Coprime v)
    (b : (ZMod (u * v))ˣ) (hb : b ^ m = -1) : signPow (u * v) m ≠ ⊤ := by
  intro htop
  let e := ZMod.chineseRemainder huv
  have hb' : (e (b : ZMod (u * v))) ^ m = -1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hb]; simp
  have hb1 : (e (b : ZMod (u * v))).1 ^ m = -1 := by
    simpa using congrArg Prod.fst hb'
  have hunit : IsUnit (e (b : ZMod (u * v))).1 :=
    (b.isUnit.map e).map (RingHom.fst (ZMod u) (ZMod v))
  have hpair : IsUnit (((e (b : ZMod (u * v))).1, 1) : ZMod u × ZMod v) :=
    Prod.isUnit_iff.2 ⟨hunit, isUnit_one⟩
  obtain ⟨c, hc⟩ := hpair.map e.symm
  have hec : e (c : ZMod (u * v)) = ((e (b : ZMod (u * v))).1, 1) := by
    rw [hc]; exact e.apply_symm_apply _
  have hcm : e ((c : ZMod (u * v)) ^ m) = (-1, 1) := by
    rw [map_pow, hec, Prod.pow_mk, hb1, one_pow]
  have hmem : c ∈ signPow (u * v) m := htop ▸ Subgroup.mem_top c
  rcases hmem with h | h
  · have h' : (c : ZMod (u * v)) ^ m = 1 := by simpa using congrArg Units.val h
    rw [h', map_one] at hcm
    exact one_ne_neg_one hu (congrArg Prod.fst hcm)
  · have h' : (c : ZMod (u * v)) ^ m = -1 := by simpa using congrArg Units.val h
    rw [h', map_neg, map_one] at hcm
    exact one_ne_neg_one hv (congrArg Prod.snd hcm).symm

/-- An odd composite number with no square prime factor splits into coprime parts `> 2`. -/
theorem exists_coprime_split {n : ℕ} (hodd : Odd n) (h1 : 1 < n) (hnp : ¬ n.Prime)
    (hsq : ¬ ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n) :
    ∃ u v : ℕ, n = u * v ∧ 2 < u ∧ 2 < v ∧ u.Coprime v := by
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  obtain ⟨v, hv⟩ := Nat.minFac_dvd n
  generalize n.minFac = p at hp hv
  subst hv
  obtain ⟨hpo, hvo⟩ := Nat.odd_mul.1 hodd
  have hv1 : v ≠ 1 := by rintro rfl; exact hnp (by simpa using hp)
  have hp2 := hp.two_le
  refine ⟨p, v, rfl, ?_, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hpo; omega
  · obtain ⟨k, hk⟩ := hvo; omega
  · refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun hd => hsq ⟨p, hp, ?_⟩
    rw [pow_two]
    exact Nat.mul_dvd_mul_left p hd

/-- For odd composite `n`, the units passing the strong test lie in a proper subgroup. -/
theorem exists_proper_subgroup (n : ℕ) (hodd : Odd n) (h1 : 1 < n) (hnp : ¬ n.Prime) :
    ∃ H : Subgroup (ZMod n)ˣ, H ≠ ⊤ ∧
      ∀ a : (ZMod n)ˣ,
        ((a : ZMod n) ^ ((n - 1) / 2 ^ padicValNat 2 (n - 1)) = 1 ∨
          ∃ r < padicValNat 2 (n - 1),
            (a : ZMod n) ^ (2 ^ r * ((n - 1) / 2 ^ padicValNat 2 (n - 1))) = -1) →
        a ∈ H := by
  have hdvd : 2 ^ padicValNat 2 (n - 1) ∣ n - 1 := pow_padicValNat_dvd
  have hs : 0 < padicValNat 2 (n - 1) := by
    have h2 : 2 ∣ n - 1 := by obtain ⟨k, hk⟩ := hodd; omega
    exact Nat.pos_of_ne_zero
      ((dvd_iff_padicValNat_ne_zero (by omega : n - 1 ≠ 0)).1 h2)
  have hd : Odd ((n - 1) / 2 ^ padicValNat 2 (n - 1)) := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro h
    have h3 : 2 ^ (padicValNat 2 (n - 1) + 1) ∣ n - 1 := by
      rw [pow_succ]
      exact (Nat.dvd_div_iff_mul_dvd hdvd).1 h
    exact pow_succ_padicValNat_not_dvd (by omega) h3
  have hsd : 2 ^ padicValNat 2 (n - 1) * ((n - 1) / 2 ^ padicValNat 2 (n - 1)) = n - 1 :=
    Nat.mul_div_cancel' hdvd
  generalize (n - 1) / 2 ^ padicValNat 2 (n - 1) = d at *
  generalize padicValNat 2 (n - 1) = s at *
  -- raising a `-1` at level `r` to any higher level gives `1`
  have step : ∀ (a : (ZMod n)ˣ) (r t : ℕ), r < t → a ^ (2 ^ r * d) = -1 →
      a ^ (2 ^ t * d) = 1 := by
    intro a r t hrt ha
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hrt
    have : 2 ^ (r + k + 1) * d = (2 ^ r * d) * (2 * 2 ^ k) := by ring
    rw [this, pow_mul, ha, pow_mul]
    simp
  have conv : ∀ a : (ZMod n)ˣ,
      ((a : ZMod n) ^ d = 1 ∨ ∃ r < s, (a : ZMod n) ^ (2 ^ r * d) = -1) →
      (a ^ d = 1 ∨ ∃ r < s, a ^ (2 ^ r * d) = -1) := by
    rintro a (h | ⟨r, hr, h⟩)
    · exact Or.inl (Units.ext (by simpa using h))
    · exact Or.inr ⟨r, hr, Units.ext (by simpa using h)⟩
  by_cases hsq : ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n
  · obtain ⟨p, hp, hpn⟩ := hsq
    obtain ⟨b, hb⟩ := exists_pow_ne_one (by omega) hp.one_lt hpn
    refine ⟨(powMonoidHom (n - 1) : (ZMod n)ˣ →* (ZMod n)ˣ).ker, ?_, ?_⟩
    · intro htop
      have : b ∈ (powMonoidHom (n - 1) : (ZMod n)ˣ →* (ZMod n)ˣ).ker :=
        htop ▸ Subgroup.mem_top b
      exact hb (by simpa [MonoidHom.mem_ker] using this)
    · intro a ha
      rw [MonoidHom.mem_ker, powMonoidHom_apply, ← hsd]
      rcases conv a ha with h | ⟨r, hr, h⟩
      · rw [mul_comm, pow_mul, h, one_pow]
      · exact step a r s hr h
  · obtain ⟨u, v, huvn, hu, hv, huv⟩ := exists_coprime_split hodd h1 hnp hsq
    classical
    let P : ℕ → Prop := fun r => r < s ∧ ∃ b : (ZMod n)ˣ, b ^ (2 ^ r * d) = -1
    have hP0 : P 0 := ⟨hs, -1, by simpa using hd.neg_one_pow⟩
    have hPr : P (Nat.findGreatest P s) := Nat.findGreatest_spec (Nat.zero_le s) hP0
    have hmax : ∀ r, P r → r ≤ Nat.findGreatest P s := fun r hr =>
      Nat.le_findGreatest hr.1.le hr
    generalize Nat.findGreatest P s = R at hPr hmax
    obtain ⟨-, b, hb⟩ := hPr
    refine ⟨signPow n (2 ^ R * d), ?_, ?_⟩
    · subst huvn
      exact signPow_ne_top hu hv huv b hb
    · intro a ha
      rw [mem_signPow]
      rcases conv a ha with h | ⟨r, hr, h⟩
      · left; rw [mul_comm, pow_mul, h, one_pow]
      · rcases (hmax r ⟨hr, a, h⟩).lt_or_eq with hlt | rfl
        · exact Or.inl (step a r R hlt h)
        · exact Or.inr h

end StrongSubgroup

#print axioms StrongSubgroup.exists_proper_subgroup
