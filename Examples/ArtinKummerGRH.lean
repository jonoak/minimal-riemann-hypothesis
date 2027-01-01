import Examples.DedekindAndMobius
import Examples.AnalyticConsequences

/-!
# Dedekind zeta GRH for cyclotomic, Kummer and quadratic fields, and prime races

All results are reductions to `dedekind_zeta_grh` (from `Examples.DedekindAndMobius`),
`legendre_prime_sum_sqrt` (from `Examples.AnalyticConsequences`) and
`primes_in_ap_sqrt_error_main` (from `Examples.PrimesInAP`), together with Mathlib.

1. `cyclotomic_dedekind_zeta_grh`: for every `n`, Mathlib's `dedekindZeta (CyclotomicField n ℚ)`
   continues analytically to `s ≠ 1` with no zeros in `1 / 2 < re s`.
2. `kummer_numberField`, `kummer_dedekind_zeta_grh`: for every integer `a` and every `n`, the
   splitting field of `X ^ n - a` over `ℚ` (the field `ℚ(ζ_n, a^(1/n))` of Hooley's 1967
   conditional proof of Artin's primitive root conjecture) is a number field whose Dedekind
   zeta function satisfies the same statement, and it contains an `n`-th root of `a`.
3. `quadratic_dedekind_zeta_grh`, `quadratic_residue_prime_race`: the same for the splitting
   field of `X ^ 2 - d`, and for every odd prime `q` the number of primes `p ≤ x` with
   `(p / q) = 1` minus the number with `(p / q) = -1` is `O(x ^ (1 / 2 + ε))`.
4. `infinite_setOf_prime_and_eq`: every reduced residue class `a mod N` contains infinitely
   many primes, deduced from the square-root error term and Chebyshev's lower bound
   `Chebyshev.pi_ge'`.
-/

open Complex Filter Topology NumberField Asymptotics Polynomial

namespace ArtinKummerGRH

/-- The splitting field over `ℚ` of any rational polynomial is a number field. -/
instance numberField_splittingField (f : ℚ[X]) : NumberField f.SplittingField where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  to_finiteDimensional := inferInstance

/-- A polynomial of positive degree has a root in its splitting field. -/
theorem exists_root_splittingField {f : ℚ[X]} (hf : 0 < f.degree) :
    ∃ α : f.SplittingField, aeval α f = 0 := by
  obtain ⟨α, hα⟩ := Splits.exists_eval_eq_zero (SplittingField.splits f)
    (by rw [degree_map]; exact hf.ne')
  exact ⟨α, by rwa [eval_map, ← aeval_def] at hα⟩

theorem degree_X_pow_sub_C_pos {n : ℕ} (hn : 0 < n) (a : ℚ) : 0 < (X ^ n - C a).degree := by
  rw [degree_X_pow_sub_C hn]
  exact_mod_cast hn

end ArtinKummerGRH

open ArtinKummerGRH

/-! ### 1. Cyclotomic fields -/

/-- **GRH for cyclotomic fields.** For every `n`, the Dedekind zeta function of `ℚ(ζ_n)`
continues analytically to `s ≠ 1` and has no zeros in `1 / 2 < re s`. -/
theorem cyclotomic_dedekind_zeta_grh (n : ℕ) :
    ∃ L : ℂ → ℂ,
      (∀ s : ℂ, 1 < s.re → L s = dedekindZeta (CyclotomicField n ℚ) s) ∧
      AnalyticOnNhd ℂ L {s : ℂ | s ≠ 1} ∧
      ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → L s ≠ 0 := by
  obtain ⟨L, -, h1, h2, h3⟩ := dedekind_zeta_grh (CyclotomicField n ℚ)
  exact ⟨L, h1, h2, h3⟩

/-! ### 2. Kummer fields `ℚ(ζ_n, a^(1/n))` -/

/-- The splitting field of `X ^ n - a` over `ℚ` is a number field. -/
theorem kummer_numberField (a : ℤ) (n : ℕ) :
    NumberField (X ^ n - C (a : ℚ)).SplittingField :=
  inferInstance

/-- The splitting field of `X ^ n - a` over `ℚ` contains an `n`-th root of `a`. -/
theorem kummer_exists_root (a : ℤ) {n : ℕ} (hn : 0 < n) :
    ∃ α : (X ^ n - C (a : ℚ)).SplittingField, α ^ n = (a : (X ^ n - C (a : ℚ)).SplittingField) := by
  obtain ⟨α, hα⟩ := exists_root_splittingField (degree_X_pow_sub_C_pos hn (a : ℚ))
  refine ⟨α, ?_⟩
  simp only [map_sub, map_pow, aeval_X, aeval_C, eq_ratCast, Rat.cast_intCast] at hα
  exact sub_eq_zero.1 hα

/-- **GRH for the Kummer fields of Artin's conjecture.** For every integer `a` and every `n`,
the Dedekind zeta function of the splitting field of `X ^ n - a` over `ℚ` continues
analytically to `s ≠ 1` and has no zeros in `1 / 2 < re s`. -/
theorem kummer_dedekind_zeta_grh (a : ℤ) (n : ℕ) :
    ∃ L : ℂ → ℂ,
      (∀ s : ℂ, 1 < s.re → L s = dedekindZeta (X ^ n - C (a : ℚ)).SplittingField s) ∧
      AnalyticOnNhd ℂ L {s : ℂ | s ≠ 1} ∧
      ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → L s ≠ 0 := by
  obtain ⟨L, -, h1, h2, h3⟩ := dedekind_zeta_grh (X ^ n - C (a : ℚ)).SplittingField
  exact ⟨L, h1, h2, h3⟩

/-! ### 3. Quadratic fields and the quadratic residue prime race -/

/-- **GRH for quadratic fields.** For every integer `d`, the splitting field of `X ^ 2 - d`
over `ℚ` contains a square root of `d`, and its Dedekind zeta function continues analytically
to `s ≠ 1` with no zeros in `1 / 2 < re s`. -/
theorem quadratic_dedekind_zeta_grh (d : ℤ) :
    (∃ α : (X ^ 2 - C (d : ℚ)).SplittingField, α ^ 2 = (d : (X ^ 2 - C (d : ℚ)).SplittingField)) ∧
    ∃ L : ℂ → ℂ,
      (∀ s : ℂ, 1 < s.re → L s = dedekindZeta (X ^ 2 - C (d : ℚ)).SplittingField s) ∧
      AnalyticOnNhd ℂ L {s : ℂ | s ≠ 1} ∧
      ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → L s ≠ 0 :=
  ⟨kummer_exists_root d two_pos, kummer_dedekind_zeta_grh d 2⟩

namespace ArtinKummerGRH

theorem legendreSym_eq_boole (q : ℕ) [Fact q.Prime] (p : ℕ) :
    (legendreSym q p : ℝ) =
      (if legendreSym q p = 1 then 1 else 0) - (if legendreSym q p = -1 then 1 else 0) := by
  by_cases h : ((p : ℤ) : ZMod q) = 0
  · rw [(legendreSym.eq_zero_iff q p).2 h]
    simp
  · rcases legendreSym.eq_one_or_neg_one q h with e | e <;> rw [e] <;> norm_num

theorem sum_legendreSym_eq (q : ℕ) [Fact q.Prime] (S : Finset ℕ) :
    ∑ p ∈ S.filter Nat.Prime, (legendreSym q p : ℝ) =
      ((S.filter (fun p : ℕ => p.Prime ∧ legendreSym q p = 1)).card : ℝ) -
      ((S.filter (fun p : ℕ => p.Prime ∧ legendreSym q p = -1)).card : ℝ) := by
  simp_rw [legendreSym_eq_boole q]
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole, Finset.filter_filter,
    Finset.filter_filter]

end ArtinKummerGRH

/-- **Quadratic residue prime race with square-root error.** For every odd prime `q` and
every `ε > 0`, `#{p ≤ x prime : (p / q) = 1} - #{p ≤ x prime : (p / q) = -1}` is
`O(x ^ (1 / 2 + ε))`. -/
theorem quadratic_residue_prime_race {q : ℕ} [Fact q.Prime] (hq : q ≠ 2) {ε : ℝ} (hε : 0 < ε) :
    (fun x : ℝ =>
      ((((Finset.range (Nat.floor x + 1)).filter
          (fun p : ℕ => p.Prime ∧ legendreSym q p = 1)).card : ℝ) -
        (((Finset.range (Nat.floor x + 1)).filter
          (fun p : ℕ => p.Prime ∧ legendreSym q p = -1)).card : ℝ)))
      =O[atTop] fun x => x ^ (1 / 2 + ε) :=
  (legendre_prime_sum_sqrt hq hε).congr_left fun _ => sum_legendreSym_eq q _

/-! ### 4. Infinitely many primes in every reduced residue class -/

namespace ArtinKummerGRH

theorem card_filter_prime_eq (n : ℕ) :
    ((Finset.range (n + 1)).filter Nat.Prime).card = Nat.primeCounting n := by
  rw [Nat.primeCounting, ← Nat.primesBelow_card_eq_primeCounting', Nat.primesBelow]

/-- `c + log x + log x * x ^ (3 / 4)` style error terms are `o(x)`. -/
theorem isLittleO_error (A B D : ℝ) :
    (fun x : ℝ => A + B * Real.log x + D * (Real.log x * x ^ (1 / 2 + 1 / 4 : ℝ)))
      =o[atTop] fun x => x := by
  have h1 : (fun _ : ℝ => A) =o[atTop] fun x : ℝ => x := isLittleO_const_id_atTop A
  have h2 : (fun x : ℝ => B * Real.log x) =o[atTop] fun x : ℝ => x :=
    Real.isLittleO_log_id_atTop.const_mul_left B
  have h3 : (fun x : ℝ => Real.log x * x ^ (1 / 2 + 1 / 4 : ℝ)) =o[atTop] fun x : ℝ => x := by
    have := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).mul_isBigO
      (isBigO_refl (fun x : ℝ => x ^ (1 / 2 + 1 / 4 : ℝ)) atTop)
    refine this.congr' .rfl ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [← Real.rpow_add hx]
    norm_num
  exact (h1.add h2).add (h3.const_mul_left D)

end ArtinKummerGRH

/-- **Dirichlet's theorem from the square-root error term.** For every `N ≠ 0` and every unit
`a` of `ZMod N` there are infinitely many primes `p` with `p ≡ a (mod N)`. The proof uses only
`π(x; N, a) = π(x) / φ(N) + O(x ^ (3 / 4))` and Chebyshev's lower bound for `π(x)`. -/
theorem infinite_setOf_prime_and_eq {N : ℕ} [NeZero N] {a : ZMod N} (ha : IsUnit a) :
    {p : ℕ | p.Prime ∧ (p : ZMod N) = a}.Infinite := by
  intro hfin
  set M : ℝ := (hfin.toFinset.card : ℝ)
  set φ : ℝ := (N.totient : ℝ)
  have hφ : 0 < φ := by
    simp only [φ]
    exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  obtain ⟨C, hC⟩ := (primes_in_ap_sqrt_error_main ha
    (show (0 : ℝ) < 1 / 4 by norm_num)).bound
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsmall := (isLittleO_error (2 * Real.log 2) (1 + φ * M) (φ * C)).bound
    (show 0 < Real.log 2 / 2 by positivity)
  obtain ⟨x, hx2, hCx, hsx⟩ := (eventually_ge_atTop (2 : ℝ)).and (hC.and hsmall) |>.exists
  have x0 : 0 < x := by linarith
  have lx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  set A : ℝ := (((Finset.range (Nat.floor x + 1)).filter
    (fun p => Nat.Prime p ∧ (p : ZMod N) = a)).card : ℝ)
  set P : ℝ := (Nat.primeCounting (Nat.floor x) : ℝ)
  set E : ℝ := x ^ (1 / 2 + 1 / 4 : ℝ)
  have hE : 0 ≤ E := Real.rpow_nonneg x0.le _
  have hA : A ≤ M := by
    simp only [A, M]
    exact_mod_cast Finset.card_le_card fun p hp => by
      simpa using (Finset.mem_filter.1 hp).2
  have hCx' : |A - 1 / φ * P| ≤ C * E := by
    have e : (((Finset.range (Nat.floor x + 1)).filter
        (fun p => Nat.Prime p ∧ (p : ZMod N) = a)).card : ℂ) -
        (1 / (N.totient : ℂ)) *
          (((Finset.range (Nat.floor x + 1)).filter Nat.Prime).card : ℂ) =
        ((A - 1 / φ * P : ℝ) : ℂ) := by
      simp only [A, P, φ, card_filter_prime_eq]
      push_cast
      ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hE] at hCx
    exact hCx
  have hP : P ≤ φ * (M + C * E) := by
    have h1 : 1 / φ * P ≤ M + C * E := by
      linarith [neg_abs_le (A - 1 / φ * P)]
    have := mul_le_mul_of_nonneg_left h1 hφ.le
    rwa [← mul_assoc, mul_one_div_cancel hφ.ne', one_mul] at this
  have hpi := Chebyshev.pi_ge' (show 1 < x by linarith)
  rw [div_le_iff₀ (Real.log_pos (by linarith))] at hpi
  have hlog : Real.log (x + 2) ≤ Real.log 2 + Real.log x := by
    rw [← Real.log_mul two_ne_zero x0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have key : (x - 1) * Real.log 2 - Real.log (x + 2) ≤ Real.log x * (φ * (M + C * E)) :=
    hpi.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hP lx)
  rw [Real.norm_of_nonneg x0.le] at hsx
  have hsx' := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hsx)
  nlinarith

#print axioms cyclotomic_dedekind_zeta_grh
#print axioms kummer_numberField
#print axioms kummer_exists_root
#print axioms kummer_dedekind_zeta_grh
#print axioms quadratic_dedekind_zeta_grh
#print axioms quadratic_residue_prime_race
#print axioms infinite_setOf_prime_and_eq
