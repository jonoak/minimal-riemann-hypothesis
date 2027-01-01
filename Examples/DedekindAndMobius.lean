import Examples.DirichletGRH

/-!
# Dedekind zeta functions and the inverse of the Riemann zeta function

All results below are reductions to the Foundations theorems `Main.riemann`, `Main.hecke`
and `Main.primeSums`, together with Mathlib.

1. `(riemannZeta s)⁻¹`, with its removable singularity at `s = 1` filled in by `0`, is analytic
   on `1 / 2 < re s`, and it continues the Moebius L-series `∑ μ(n) n^(-s)`.
2. For every number field `K` the Hecke L-function of the trivial character is Mathlib's
   `NumberField.dedekindZeta K` on `1 < re s`, is analytic away from `s = 1` and has no zeros
   in `1 / 2 < re s`. Prime ideal sums of non-power Hecke characters are `O(x^(1/2 + ε))`.
3. For a nonprincipal Dirichlet character `χ`, `(χ.LFunction s)⁻¹` is analytic on
   `1 / 2 < re s` and continues the twisted Moebius L-series `∑ χ(n) μ(n) n^(-s)`.
-/

namespace DedekindAndMobius
open NumberField Complex Filter Topology GaussianFoundations

/-! ### The inverse of the Riemann zeta function -/

/-- `(s - 1) * ζ(s)`, with its limit value `1` at `s = 1`. -/
noncomputable def zetaReg : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1

theorem zetaReg_of_ne {s : ℂ} (h : s ≠ 1) : zetaReg s = (s - 1) * riemannZeta s :=
  Function.update_of_ne h _ _

theorem differentiable_zetaReg : Differentiable ℂ zetaReg := by
  have off (s : ℂ) (h : s ≠ 1) : DifferentiableAt ℂ zetaReg s := by
    have e : (fun z => (z - 1) * riemannZeta z) =ᶠ[𝓝 s] zetaReg :=
      (eventually_ne_nhds h).mono fun z hz => (zetaReg_of_ne hz).symm
    exact (((differentiableAt_id.sub_const 1).mul
      (differentiableAt_riemannZeta h))).congr_of_eventuallyEq e.symm
  intro s
  rcases eq_or_ne s 1 with rfl | h
  · refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (eventually_nhdsWithin_of_forall fun z hz => off z hz) ?_).differentiableAt
    exact continuousAt_update_same.2 riemannZeta_residue_one
  · exact off s h

/-- `ζ` has no zeros in `1 / 2 < re s` other than possibly the junk value at `s = 1`. -/
theorem riemannZeta_ne_zero {s : ℂ} (hs : 1 / 2 < s.re) (h1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  rcases le_or_gt 1 s.re with l | l
  · exact riemannZeta_ne_zero_of_one_le_re l
  · intro z
    have triv : ¬∃ n : ℕ, s = -2 * (n + 1) := by
      rintro ⟨n, rfl⟩
      have : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
      rw [this] at hs
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    have := Main.riemann s z triv h1
    linarith

theorem zetaReg_ne_zero {s : ℂ} (hs : 1 / 2 < s.re) : zetaReg s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h
  · simp [zetaReg]
  · rw [zetaReg_of_ne h]
    exact mul_ne_zero (sub_ne_zero.2 h) (riemannZeta_ne_zero hs h)

/-- The analytic continuation of `1 / ζ`. -/
noncomputable def invZeta (s : ℂ) : ℂ := (s - 1) * (zetaReg s)⁻¹

theorem invZeta_eq : invZeta = Function.update (fun s => (riemannZeta s)⁻¹) 1 0 := by
  funext s
  rcases eq_or_ne s 1 with rfl | h
  · simp [invZeta]
  · rw [Function.update_of_ne h, invZeta, zetaReg_of_ne h, mul_inv,
      ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.2 h), one_mul]

theorem analyticOnNhd_invZeta : AnalyticOnNhd ℂ invZeta {s : ℂ | 1 / 2 < s.re} := fun s hs =>
  (analyticAt_id.sub analyticAt_const).mul
    ((differentiable_zetaReg.analyticAt s).inv (zetaReg_ne_zero hs))

/-! ### Dedekind zeta functions -/

variable (K : Type) [Field K] [NumberField K]

open Classical in
/-- The trivial Hecke character of `K`, with modulus `⊤`. -/
noncomputable def trivialHecke : Statement.Hecke K where
  χ :=
    { toFun 𝔞 := if 𝔞 = ⊥ then 0 else 1
      map_zero' := by simp
      map_one' := by simp
      map_mul' 𝔞 𝔟 := by
        by_cases a : 𝔞 = ⊥ <;> by_cases b : 𝔟 = ⊥ <;> simp [a, b] }
  𝔪 := ⊤
  ne_bot := top_ne_bot
  norm_eq 𝔞 h _ := by simp [h]
  eq_zero 𝔞 c := (c (by rw [← Ideal.one_eq_top]; exact isCoprime_one_right)).elim
  t _ := 0
  n _ := 0
  principal a a0 _ := by simp [a0]

variable {K}

theorem trivialHecke_apply {𝔞 : Ideal (𝓞 K)} (h : 𝔞 ≠ ⊥) : (trivialHecke K).χ 𝔞 = 1 := by
  simp [trivialHecke, h]

theorem trivialHecke_bot : (trivialHecke K).χ ⊥ = 0 := by simp [trivialHecke]

theorem absNorm_span_natCast (n : ℕ) :
    (Ideal.span {(n : 𝓞 K)}).absNorm = n ^ Module.finrank ℚ K := by
  rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ _), Algebra.norm_algebraMap,
    RingOfIntegers.rank]
  simp [Int.natAbs_pow]

theorem trivialHecke_isPower {w : ℂ} (h : (trivialHecke K).IsPower w) : w = 0 := by
  have d : 0 < Module.finrank ℚ K := Module.finrank_pos
  have one (n : ℕ) (hn : n ≠ 0) : ((n ^ Module.finrank ℚ K : ℕ) : ℂ) ^ w = 1 := by
    have b : Ideal.span {(n : 𝓞 K)} ≠ ⊥ := by simpa using hn
    have := h _ b (show IsCoprime _ (⊤ : Ideal (𝓞 K)) by
      rw [← Ideal.one_eq_top]; exact isCoprime_one_right)
    rw [trivialHecke_apply b, absNorm_span_natCast] at this
    exact this.symm
  exact DirichletGRH.eq_zero_of_cpow_eq_one (Nat.one_lt_pow d.ne' (by norm_num))
    (Nat.one_lt_pow d.ne' (by norm_num)) (Nat.Coprime.pow _ _ (by norm_num))
    (one 2 (by norm_num)) (one 3 (by norm_num))

theorem not_isPower {s : ℂ} (h : s ≠ 1) : ¬(trivialHecke K).IsPower (s - 1) :=
  fun p => h (sub_eq_zero.1 (trivialHecke_isPower p))

/-- The Hecke series of the trivial character is the sum of `N(𝔞)^(-s)` over all ideals. -/
theorem hasSum_absNorm {L : ℂ → ℂ} (hL : (trivialHecke K).IsHeckeLFunction L) {s : ℂ}
    (hs : 1 < s.re) : HasSum (fun 𝔞 : Ideal (𝓞 K) => (𝔞.absNorm : ℂ) ^ (-s)) (L s) := by
  have s0 : -s ≠ 0 := neg_ne_zero.2 fun e => by simp [e] at hs; linarith
  refine (hL.hasSum s hs).congr_fun fun 𝔞 => ?_
  rcases eq_or_ne 𝔞 ⊥ with rfl | b
  · simp [zero_cpow s0]
  · rw [trivialHecke_apply b, cpow_neg, one_div]

/-- The Hecke L-function of the trivial character agrees with Mathlib's Dedekind zeta
function on `1 < re s`. -/
theorem eq_dedekindZeta {L : ℂ → ℂ} (hL : (trivialHecke K).IsHeckeLFunction L) {s : ℂ}
    (hs : 1 < s.re) : L s = dedekindZeta K s := by
  have s0 : -s ≠ 0 := neg_ne_zero.2 fun e => by simp [e] at hs; linarith
  have H := (Equiv.sigmaFiberEquiv fun 𝔞 : Ideal (𝓞 K) => 𝔞.absNorm).hasSum_iff.2
    (hasSum_absNorm hL hs)
  have fib (n : ℕ) : HasSum (fun c : {𝔞 : Ideal (𝓞 K) // 𝔞.absNorm = n} =>
      ((c.1.absNorm : ℕ) : ℂ) ^ (-s))
      (LSeries.term (fun n => (Nat.card {I : Ideal (𝓞 K) // I.absNorm = n} : ℂ)) s n) := by
    have : Finite {𝔞 : Ideal (𝓞 K) // 𝔞.absNorm = n} :=
      (Ideal.finite_setOfPred_absNorm_eq n).to_subtype
    let _ := Fintype.ofFinite {𝔞 : Ideal (𝓞 K) // 𝔞.absNorm = n}
    have e : LSeries.term (fun n => (Nat.card {I : Ideal (𝓞 K) // I.absNorm = n} : ℂ)) s n =
        ∑ _c : {𝔞 : Ideal (𝓞 K) // 𝔞.absNorm = n}, ((n : ℕ) : ℂ) ^ (-s) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, nsmul_eq_mul]
      rcases eq_or_ne n 0 with rfl | n0
      · simp [zero_cpow s0]
      · rw [LSeries.term_of_ne_zero n0, cpow_neg, div_eq_mul_inv]
    rw [e]
    convert hasSum_fintype _ using 2 with c
    rw [c.2]
  rw [dedekindZeta, LSeries, (H.sigma fib).tsum_eq]

end DedekindAndMobius

open Complex Filter Topology NumberField GaussianFoundations DedekindAndMobius
open scoped ArithmeticFunction.Moebius

/-! ### 1. The Moebius L-series and `1 / ζ` on `1 / 2 < re s` -/

/-- `1 / ζ(s)`, with the value `0` at the pole `s = 1`, is analytic on all of `1 / 2 < re s`. -/
theorem analyticOnNhd_inv_riemannZeta :
    AnalyticOnNhd ℂ (Function.update (fun s => (riemannZeta s)⁻¹) 1 0) {s : ℂ | 1 / 2 < s.re} :=
  invZeta_eq ▸ analyticOnNhd_invZeta

/-- The Moebius L-series `∑ μ(n) n^(-s)` continues analytically to `1 / 2 < re s`,
with value `0` at `s = 1` and equal to `1 / ζ(s)` elsewhere. -/
theorem moebius_LSeries_continuation :
    ∃ M : ℂ → ℂ, AnalyticOnNhd ℂ M {s : ℂ | 1 / 2 < s.re} ∧
      (∀ s : ℂ, 1 < s.re → LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s = M s) ∧
      M 1 = 0 ∧ ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → M s * riemannZeta s = 1 := by
  refine ⟨_, analyticOnNhd_inv_riemannZeta, fun s hs => ?_, by simp, fun s hs h1 => ?_⟩
  · have h1 : s ≠ 1 := fun e => by simp [e] at hs
    have := LSeries_one_mul_Lseries_moebius hs
    rw [LSeries_one_eq_riemannZeta hs] at this
    rw [Function.update_of_ne h1, eq_inv_of_mul_eq_one_right this]
  · rw [Function.update_of_ne h1, inv_mul_cancel₀ (riemannZeta_ne_zero hs h1)]

/-! ### 2. Dedekind zeta functions of all number fields -/

/-- **GRH for Dedekind zeta functions.** For every number field `K` there is a function `L`,
equal to `∑ N(𝔞)^(-s)` and to Mathlib's `dedekindZeta K` on `1 < re s`, analytic on `s ≠ 1`,
with no zeros in `1 / 2 < re s`. -/
theorem dedekind_zeta_grh (K : Type) [Field K] [NumberField K] :
    ∃ L : ℂ → ℂ,
      (∀ s : ℂ, 1 < s.re → L s = ∑' 𝔞 : Ideal (𝓞 K), (𝔞.absNorm : ℂ) ^ (-s)) ∧
      (∀ s : ℂ, 1 < s.re → L s = dedekindZeta K s) ∧
      AnalyticOnNhd ℂ L {s : ℂ | s ≠ 1} ∧
      ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → L s ≠ 0 := by
  obtain ⟨L, hL, ne⟩ := Main.hecke K (trivialHecke K)
  exact ⟨L, fun s hs => (hasSum_absNorm hL hs).tsum_eq.symm, fun s hs => eq_dedekindZeta hL hs,
    fun s h => hL.analytic s (not_isPower h), fun s hs h => ne s hs (not_isPower h)⟩

/-- **Square-root cancellation in prime ideal sums.** For every number field `K` and every Hecke
character `ψ` of `K` that is not a power of the norm, `∑_{N𝔭 ≤ x} ψ(𝔭) = O(x^(1/2 + ε))`. -/
theorem number_field_prime_ideal_sum_sqrt (K : Type) [Field K] [NumberField K]
    (ψ : Statement.Hecke K) (hψ : ∀ s, ¬ψ.IsPower s) (ε : ℝ) (hε : 0 < ε) :
    (fun x : ℝ => ∑ᶠ (𝔭 : Ideal (𝓞 K)) (_ : 𝔭.IsMaximal ∧ 𝔭.absNorm ≤ x), ψ.χ 𝔭)
      =O[atTop] fun x => x ^ (1 / 2 + ε) :=
  Main.primeSums K ψ hψ ε hε

/-! ### 3. Twisted Moebius L-series -/

/-- For a nonprincipal Dirichlet character `χ`, `1 / L(χ, s)` is analytic on `1 / 2 < re s`
and continues the twisted Moebius series `∑ χ(n) μ(n) n^(-s)`. -/
theorem twisted_moebius_LSeries_continuation {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) :
    AnalyticOnNhd ℂ (fun s => (DirichletCharacter.LFunction χ s)⁻¹) {s : ℂ | 1 / 2 < s.re} ∧
      ∀ s : ℂ, 1 < s.re →
        LSeries (fun n => χ n * (ArithmeticFunction.moebius n : ℂ)) s =
          (DirichletCharacter.LFunction χ s)⁻¹ := by
  refine ⟨fun s hs => ((DirichletCharacter.differentiable_LFunction hχ).analyticAt s).inv
    (dirichlet_grh_ne_one hχ s hs), fun s hs => ?_⟩
  have := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  rw [← DirichletCharacter.LFunction_eq_LSeries χ hs] at this
  exact eq_inv_of_mul_eq_one_right this

#print axioms analyticOnNhd_inv_riemannZeta
#print axioms moebius_LSeries_continuation
#print axioms dedekind_zeta_grh
#print axioms number_field_prime_ideal_sum_sqrt
#print axioms twisted_moebius_LSeries_continuation
