import Examples.DirichletGRH
import Examples.PrimesInAP

/-!
# Analytic number theory consequences on top of `Verify`

All statements below use only Mathlib vocabulary (`DirichletCharacter.LFunction`,
`riemannZeta`, `LSeries`, `ArithmeticFunction.vonMangoldt`, `legendreSym`).

* `primitive_dirichlet_grh_critical_line`: every zero of the L-function of a primitive
  Dirichlet character in the critical strip `0 < re s < 1` lies on `re s = 1 / 2`.
  The right half comes from `dirichlet_grh`; the left half is transported through
  Mathlib's functional equation `DirichletCharacter.IsPrimitive.completedLFunction_one_sub`
  applied to `χ⁻¹`, which is again primitive by `DirichletCharacter.conductor_inv`.
* `legendre_prime_sum_sqrt`: for every odd prime `q`,
  `∑_{p ≤ x} (p / q) = O(x ^ (1 / 2 + ε))`.
* `analyticOnNhd_logDeriv_riemannZeta`, `analyticOnNhd_logDeriv_LFunction`: the logarithmic
  derivatives of `ζ` and of every Dirichlet L-function are analytic on
  `{s | 1 / 2 < re s ∧ s ≠ 1}`.
* `vonMangoldt_LSeries_continuation`, `twist_vonMangoldt_LSeries_continuation`: the L-series
  of `Λ` and of `χ · Λ` continue analytically from `re s > 1` to that region.
-/

open Complex Filter Asymptotics Topology

namespace AnalyticConsequences

/-- Nonvanishing of the Archimedean factor in the right half plane. -/
theorem gammaFactor_ne_zero {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.gammaFactor χ s ≠ 0 := by
  rcases χ.even_or_odd with h | h
  · rw [h.gammaFactor_def]
    exact Gammaℝ_ne_zero_of_re_pos hs
  · rw [h.gammaFactor_def]
    exact Gammaℝ_ne_zero_of_re_pos (by rw [add_re, one_re]; linarith)

/-- In the right half plane a zero of `LFunction` is a zero of `completedLFunction`
and conversely. -/
theorem LFunction_eq_zero_iff {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s = 0 ↔ DirichletCharacter.completedLFunction χ s = 0 := by
  have s0 : s ≠ 0 := fun h => by simp [h] at hs
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (.inl s0),
    div_eq_zero_iff, or_iff_left (gammaFactor_ne_zero χ hs)]

theorem isPrimitive_inv {N : ℕ} {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    χ⁻¹.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
  exact hχ

/-- The left half of the critical strip: no zeros with `0 < re s < 1 / 2`. -/
theorem primitive_LFunction_ne_zero_left {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) {s : ℂ} (h0 : 0 < s.re) (h12 : s.re < 1 / 2) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  intro hz
  have hΛ : DirichletCharacter.completedLFunction χ s = 0 := (LFunction_eq_zero_iff χ h0).1 hz
  -- Functional equation for `χ⁻¹` at `s`: `Λ(χ⁻¹, 1 - s) = N ^ (s - 1/2) ε(χ⁻¹) Λ(χ, s)`.
  have fe := (isPrimitive_inv hχ).completedLFunction_one_sub s
  rw [inv_inv, hΛ, mul_zero] at fe
  have hre : (1 - s).re = 1 - s.re := by simp
  have t0 : 0 < (1 - s).re := by rw [hre]; linarith
  have t12 : 1 / 2 < (1 - s).re := by rw [hre]; linarith
  have t1 : 1 - s ≠ 1 := fun h => by
    have := congrArg re h
    rw [hre, one_re] at this
    linarith
  exact dirichlet_grh χ⁻¹ (1 - s) t12 t1 ((LFunction_eq_zero_iff χ⁻¹ t0).2 fe)

end AnalyticConsequences

open AnalyticConsequences

/-- **Critical-line GRH for primitive Dirichlet characters.** Every zero of
`DirichletCharacter.LFunction χ` in the critical strip lies on `re s = 1 / 2`. -/
theorem primitive_dirichlet_grh_critical_line {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1)
    (hz : DirichletCharacter.LFunction χ s = 0) : s.re = 1 / 2 := by
  rcases lt_trichotomy s.re (1 / 2) with h | h | h
  · exact (primitive_LFunction_ne_zero_left hχ h0 h hz).elim
  · exact h
  · have s1 : s ≠ 1 := fun e => by rw [e, one_re] at h1; exact lt_irrefl _ h1
    exact (dirichlet_grh χ s h s1 hz).elim

/-- For a primitive character the L-function has no zeros on `re s = 1`, hence none in the
closed half plane `re s ≥ 1` either apart from the pole. Combined with the critical line
statement: every zero with `0 < re s` and `s ≠ 1` lies on `re s = 1 / 2`. -/
theorem primitive_dirichlet_grh {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (s : ℂ) (h0 : 0 < s.re) (s1 : s ≠ 1)
    (hz : DirichletCharacter.LFunction χ s = 0) : s.re = 1 / 2 := by
  rcases lt_or_ge s.re 1 with h | h
  · exact primitive_dirichlet_grh_critical_line hχ s h0 h hz
  · exact (dirichlet_grh χ s (by linarith) s1 hz).elim

/-- The quadratic character `· / q` as a complex Dirichlet character modulo `q`. -/
noncomputable def AnalyticConsequences.legendreChar (q : ℕ) [Fact q.Prime] :
    DirichletCharacter ℂ q :=
  (quadraticChar (ZMod q)).ringHomComp (Int.castRingHom ℂ)

theorem AnalyticConsequences.legendreChar_apply (q : ℕ) [Fact q.Prime] (n : ℕ) :
    legendreChar q (n : ZMod q) = (legendreSym q n : ℂ) := by
  simp [legendreChar, legendreSym, MulChar.ringHomComp_apply]

theorem AnalyticConsequences.legendreChar_ne_one {q : ℕ} [Fact q.Prime] (hq : q ≠ 2) :
    legendreChar q ≠ 1 :=
  (MulChar.ringHomComp_ne_one_iff (RingHom.injective_int _)).2
    (quadraticChar_ne_one (by rwa [ZMod.ringChar_zmod_n]))

/-- **Square-root cancellation for Legendre symbols over primes.** For every odd prime `q`
and every `ε > 0`, `∑_{p ≤ x} (p / q) = O(x ^ (1 / 2 + ε))`. -/
theorem legendre_prime_sum_sqrt {q : ℕ} [Fact q.Prime] (hq : q ≠ 2) {ε : ℝ} (hε : 0 < ε) :
    (fun x : ℝ => ∑ p ∈ (Finset.range (Nat.floor x + 1)).filter Nat.Prime,
        (legendreSym q p : ℝ))
      =O[atTop] fun x => x ^ (1 / 2 + ε) := by
  have h := dirichlet_prime_sum_sqrt (legendreChar_ne_one hq) hε
  refine IsBigO.of_norm_left ((h.norm_left).congr_left fun x => ?_)
  simp only [legendreChar_apply]
  rw [← norm_real, ofReal_sum]
  simp

/-- `ζ` does not vanish on `{s | 1 / 2 < re s ∧ s ≠ 1}`. -/
theorem riemannZeta_ne_zero_of_half_lt_re {s : ℂ} (hs : 1 / 2 < s.re) (s1 : s ≠ 1) :
    riemannZeta s ≠ 0 := by
  intro hz
  have triv : ¬∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    have : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    rw [this] at hs
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have := riemann_hypothesis s hz triv s1
  linarith

/-- The logarithmic derivative `ζ' / ζ` is analytic on `{s | 1 / 2 < re s ∧ s ≠ 1}`:
the analytic input behind `ψ(x) = x + O(x ^ (1 / 2 + ε))`. -/
theorem analyticOnNhd_logDeriv_riemannZeta :
    AnalyticOnNhd ℂ (fun s => deriv riemannZeta s / riemannZeta s)
      {s : ℂ | 1 / 2 < s.re ∧ s ≠ 1} := by
  have d : DifferentiableOn ℂ riemannZeta {1}ᶜ := fun z hz =>
    (differentiableAt_riemannZeta hz).differentiableWithinAt
  have a : AnalyticOnNhd ℂ riemannZeta {1}ᶜ := d.analyticOnNhd isOpen_compl_singleton
  have sub : {s : ℂ | 1 / 2 < s.re ∧ s ≠ 1} ⊆ {1}ᶜ := fun s hs => hs.2
  exact (a.deriv.mono sub).div (a.mono sub) fun s hs =>
    riemannZeta_ne_zero_of_half_lt_re hs.1 hs.2

/-- For every Dirichlet character, `L'(χ, s) / L(χ, s)` is analytic on
`{s | 1 / 2 < re s ∧ s ≠ 1}`. -/
theorem analyticOnNhd_logDeriv_LFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    AnalyticOnNhd ℂ
      (fun s => deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s)
      {s : ℂ | 1 / 2 < s.re ∧ s ≠ 1} := by
  have d : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) {1}ᶜ := fun z hz =>
    (χ.differentiableAt_LFunction z (.inl hz)).differentiableWithinAt
  have a := d.analyticOnNhd isOpen_compl_singleton
  have sub : {s : ℂ | 1 / 2 < s.re ∧ s ≠ 1} ⊆ {1}ᶜ := fun s hs => hs.2
  exact (a.deriv.mono sub).div (a.mono sub) fun s hs => dirichlet_grh χ s hs.1 hs.2

/-- **Analytic continuation of `∑ Λ(n) n⁻ˢ`.** The L-series of the von Mangoldt function
extends from `re s > 1` to an analytic function on `{s | 1 / 2 < re s ∧ s ≠ 1}`. -/
theorem vonMangoldt_LSeries_continuation :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {s : ℂ | 1 / 2 < s.re ∧ s ≠ 1} ∧
      ∀ s : ℂ, 1 < s.re →
        F s = LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  refine ⟨fun s => -(deriv riemannZeta s / riemannZeta s),
    analyticOnNhd_logDeriv_riemannZeta.neg, fun s hs => ?_⟩
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, neg_div]

/-- **Analytic continuation of `∑ χ(n) Λ(n) n⁻ˢ`** for every Dirichlet character. -/
theorem twist_vonMangoldt_LSeries_continuation {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {s : ℂ | 1 / 2 < s.re ∧ s ≠ 1} ∧
      ∀ s : ℂ, 1 < s.re →
        F s = LSeries (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  refine ⟨fun s => -(deriv (DirichletCharacter.LFunction χ) s /
      DirichletCharacter.LFunction χ s), (analyticOnNhd_logDeriv_LFunction χ).neg,
    fun s hs => ?_⟩
  have ev : DirichletCharacter.LFunction χ =ᶠ[𝓝 s] LSeries (fun n => χ n) :=
    (continuous_re.continuousAt.eventually (lt_mem_nhds hs)).mono fun z hz =>
      DirichletCharacter.LFunction_eq_LSeries χ hz
  have := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  simp only [ev.deriv_eq, ev.eq_of_nhds]
  rw [← neg_div]
  exact this.symm

#print axioms primitive_dirichlet_grh_critical_line
#print axioms primitive_dirichlet_grh
#print axioms legendre_prime_sum_sqrt
#print axioms analyticOnNhd_logDeriv_riemannZeta
#print axioms analyticOnNhd_logDeriv_LFunction
#print axioms vonMangoldt_LSeries_continuation
#print axioms twist_vonMangoldt_LSeries_continuation
