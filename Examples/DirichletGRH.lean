import GaussianModel.Foundations.RiemannHypothesisAndCodes

/-!
# The Riemann hypothesis for Mathlib's Dirichlet L-functions

Every Dirichlet character mod `N`, primitive or not, is turned into a Hecke character of `ℚ`
with modulus `(N)`. The Hecke theorem of the Foundations then gives the nonvanishing of
`DirichletCharacter.LFunction` on `1 / 2 < re s` by uniqueness of analytic continuation.
-/

namespace DirichletGRH
open NumberField Complex Filter Topology GaussianFoundations

theorem absNorm_span_natCast (n : ℕ) : (Ideal.span {(n : 𝓞 ℚ)}).absNorm = n := by
  rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ _), Algebra.norm_algebraMap,
    RingOfIntegers.rank]
  simp

theorem absNorm_span_intCast (z : ℤ) : (Ideal.span {(z : 𝓞 ℚ)}).absNorm = z.natAbs := by
  rw [Ideal.absNorm_span_singleton, ← eq_intCast (algebraMap ℤ (𝓞 ℚ)), Algebra.norm_algebraMap,
    RingOfIntegers.rank]
  simp

theorem span_absNorm (𝔞 : Ideal (𝓞 ℚ)) : Ideal.span {(𝔞.absNorm : 𝓞 ℚ)} = 𝔞 := by
  let e := Rat.ringOfIntegersEquiv.symm
  have h : Ideal.span {((𝔞.comap e).absNorm : 𝓞 ℚ)} = 𝔞 := by
    refine .trans ?_ (Ideal.map_comap_of_surjective e e.surjective 𝔞)
    conv_rhs => rw [← Int.ideal_span_absNorm_eq_self (𝔞.comap e), Ideal.map_span,
      Set.image_singleton, map_natCast]
  have k := absNorm_span_natCast (𝔞.comap e).absNorm
  rw [h] at k
  rw [k, h]

theorem exists_intCast (a : 𝓞 ℚ) : ∃ z : ℤ, (z : 𝓞 ℚ) = a :=
  ⟨Rat.ringOfIntegersEquiv a, by
    rw [← eq_intCast (Rat.ringOfIntegersEquiv.symm : ℤ →+* 𝓞 ℚ)]
    exact Rat.ringOfIntegersEquiv.symm_apply_apply a⟩

theorem natCast_dvd_intCast (n : ℕ) (z : ℤ) : (n : 𝓞 ℚ) ∣ z ↔ (n : ℤ) ∣ z := by
  rw [← map_dvd_iff Rat.ringOfIntegersEquiv, map_natCast, map_intCast, Int.cast_id]

theorem isCoprime_iff (N : ℕ) (𝔞 : Ideal (𝓞 ℚ)) :
    IsCoprime 𝔞 (.span {(N : 𝓞 ℚ)}) ↔ IsUnit (𝔞.absNorm : ZMod N) := by
  rw [ZMod.isUnit_iff_coprime]
  conv_lhs => rw [← span_absNorm 𝔞]
  rw [Ideal.isCoprime_span_singleton_iff, ← Nat.isCoprime_iff_coprime]
  constructor
  · intro h
    simpa using h.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ)
  · intro h
    simpa using h.map (algebraMap ℤ (𝓞 ℚ))

variable {N : ℕ} [NeZero N]

open Classical in
/-- The Hecke character of `ℚ` attached to a Dirichlet character. -/
noncomputable def toHecke (χ : DirichletCharacter ℂ N) : Statement.Hecke ℚ where
  χ :=
    { toFun 𝔞 := if 𝔞 = ⊥ then 0 else χ (𝔞.absNorm : ZMod N)
      map_zero' := by simp
      map_one' := by simp
      map_mul' 𝔞 𝔟 := by
        by_cases a : 𝔞 = ⊥ <;> by_cases b : 𝔟 = ⊥ <;> simp [a, b] }
  𝔪 := .span {(N : 𝓞 ℚ)}
  ne_bot := by simp [NeZero.ne N]
  norm_eq 𝔞 z c := by
    obtain ⟨u, hu⟩ := (isCoprime_iff N 𝔞).1 c
    simp [z, ← hu]
  eq_zero 𝔞 c := by
    simp [χ.map_nonunit (mt (isCoprime_iff N 𝔞).2 c)]
  t _ := 0
  n _ := if χ (-1) = 1 then 0 else 1
  principal a a0 ha := by
    obtain ⟨z, rfl⟩ := exists_intCast a
    have z0 : z ≠ 0 := by rintro rfl; simp at a0
    have hz : (z : ZMod N) = 1 := by
      rw [Ideal.mem_span_singleton, ← Int.cast_one, ← Int.cast_sub, natCast_dvd_intCast,
        ← ZMod.intCast_zmod_eq_zero_iff_dvd] at ha
      simpa [sub_eq_zero] using ha
    have hv (v : InfinitePlace ℚ) : v (((z : 𝓞 ℚ) : ℚ)) = |(z : ℝ)| := by
      rw [← InfinitePlace.norm_embedding_eq]; simp
    have he (v : InfinitePlace ℚ) : v.embedding (((z : 𝓞 ℚ) : ℚ)) = z := by simp
    have hs : (Ideal.span {(z : 𝓞 ℚ)}) ≠ ⊥ := by simpa using z0
    rw [Fintype.prod_subsingleton _ (Classical.arbitrary (InfinitePlace ℚ))]
    simp only [MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, ite_eq_right hs, hv, he, absNorm_span_intCast]
    rcases lt_or_gt_of_ne z0 with l | l
    · have hn : ((z.natAbs : ℕ) : ZMod N) = -1 := by
        rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos l.le, Int.cast_neg, hz]
      have q : (z : ℂ) / ((|(z : ℝ)| : ℝ) : ℂ) = -1 := by
        rw [abs_of_neg (by exact_mod_cast l)]
        push_cast
        rw [div_neg, div_self (by exact_mod_cast z0)]
      rw [hn, q]
      rcases χ.even_or_odd with h | h
      · have h' : χ (-1) = 1 := h
        simp [h']
      · have h' : χ (-1) = -1 := h
        norm_num [h']
    · have hn : ((z.natAbs : ℕ) : ZMod N) = 1 := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg l.le, hz]
      have q : (z : ℂ) / ((|(z : ℝ)| : ℝ) : ℂ) = 1 := by
        rw [abs_of_pos (by exact_mod_cast l)]
        push_cast
        rw [div_self (by exact_mod_cast z0)]
      rw [hn, q]
      simp

theorem toHecke_span (χ : DirichletCharacter ℂ N) {n : ℕ} (h : n ≠ 0) :
    (toHecke χ).χ (.span {(n : 𝓞 ℚ)}) = χ n := by
  have hs : (Ideal.span {(n : 𝓞 ℚ)}) ≠ ⊥ := by simpa using h
  simp [toHecke, hs, absNorm_span_natCast, -Ideal.absNorm_span_singleton]

/-- The Hecke series of `toHecke χ` is the Dirichlet series of `χ`. -/
theorem eq_LFunction {χ : DirichletCharacter ℂ N} {L : ℂ → ℂ} (h : (toHecke χ).IsHeckeLFunction L)
    {s : ℂ} (hs : 1 < s.re) : L s = DirichletCharacter.LFunction χ s := by
  have inj : Function.Injective fun n : ℕ => Ideal.span {(n : 𝓞 ℚ)} :=
    Function.LeftInverse.injective absNorm_span_natCast
  have H := (inj.hasSum_iff fun 𝔞 n => (n ⟨_, span_absNorm 𝔞⟩).elim).2 (h.hasSum s hs)
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs, LSeries, ← H.tsum_eq]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | z
  · simp [LSeries.term]
  · simp [LSeries.term_of_ne_zero z, toHecke_span χ z, absNorm_span_natCast,
      -Ideal.absNorm_span_singleton]

theorem power_apply {χ : DirichletCharacter ℂ N} {w : ℂ} (h : (toHecke χ).IsPower w) {n : ℕ}
    (n0 : n ≠ 0) (u : IsUnit (n : ZMod N)) : χ n = (n : ℂ) ^ w := by
  have := h (.span {(n : 𝓞 ℚ)}) (by simpa using n0)
    ((isCoprime_iff N _).2 (by rwa [absNorm_span_natCast]))
  rwa [toHecke_span χ n0, absNorm_span_natCast] at this

/-- Two coprime integers above one cannot both have trivial `w`-th power unless `w = 0`. -/
theorem eq_zero_of_cpow_eq_one {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (c : a.Coprime b) {w : ℂ}
    (h : (a : ℂ) ^ w = 1) (k : (b : ℂ) ^ w = 1) : w = 0 := by
  by_contra w0
  rw [cpow_def_of_ne_zero (by norm_cast; lia), exp_eq_one_iff] at h k
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := k
  rw [← natCast_log] at hm hn
  have la : 0 < Real.log a := Real.log_pos (by exact_mod_cast ha)
  have m0 : m ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (ofReal_ne_zero.2 la.ne') w0 (by rw [hm]; simp)
  have e : (n : ℝ) * Real.log a = m * Real.log b := by
    have : (n : ℂ) * Real.log a = m * Real.log b :=
      mul_right_cancel₀ (mul_ne_zero w0 two_pi_I_ne_zero)
        (by linear_combination (n * (2 * Real.pi * I)) * hm - (m * (2 * Real.pi * I)) * hn)
    exact_mod_cast this
  have e' : (n.natAbs : ℝ) * Real.log a = m.natAbs * Real.log b := by
    have := congrArg abs e
    rwa [abs_mul, abs_mul, abs_of_pos la, abs_of_pos (Real.log_pos (by exact_mod_cast hb)),
      ← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.cast_natCast,
      Int.cast_natCast] at this
  rw [← Real.log_pow, ← Real.log_pow] at e'
  have p : a ^ n.natAbs = b ^ m.natAbs := by
    have := Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) e'
    exact_mod_cast this
  have q := (c.pow n.natAbs m.natAbs)
  rw [p, Nat.coprime_self] at q
  exact (Nat.one_lt_pow (Int.natAbs_ne_zero.2 m0) hb).ne' q

theorem isPower_eq_zero {χ : DirichletCharacter ℂ N} {w : ℂ} (h : (toHecke χ).IsPower w) :
    w = 0 := by
  have N0 : 0 < N := NeZero.pos N
  have one (k : ℕ) : ((1 + k * N : ℕ) : ℂ) ^ w = 1 := by
    rw [← power_apply h (by lia) (by simp)]
    simp
  refine eq_zero_of_cpow_eq_one (a := 1 + 1 * N) (b := 1 + 2 * N) (by lia) (by lia) ?_
    (one 1) (one 2)
  rw [← Nat.isCoprime_iff_coprime]
  exact ⟨2, -1, by push_cast; ring⟩

theorem isPower_eq_one {χ : DirichletCharacter ℂ N} {w : ℂ} (h : (toHecke χ).IsPower w) :
    χ = 1 := by
  obtain rfl := isPower_eq_zero h
  refine MulChar.ext fun u => ?_
  have e : (((u : ZMod N).val + N : ℕ) : ZMod N) = u := by simp
  have := power_apply h (n := (u : ZMod N).val + N) (by have := NeZero.pos N; lia)
    (by rw [e]; exact u.isUnit)
  rw [e, cpow_zero] at this
  rw [this, MulChar.one_apply_coe]

end DirichletGRH

open Complex Filter Topology GaussianFoundations DirichletGRH

/-- **Generalized Riemann hypothesis** for all Dirichlet characters, primitive or imprimitive:
no zeros in `1 / 2 < re s` away from `s = 1`. -/
theorem dirichlet_grh {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (s : ℂ) (hs : 1 / 2 < s.re) (h1 : s ≠ 1) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  obtain ⟨L, hL, ne⟩ := Main.hecke ℚ (toHecke χ)
  have np (z : ℂ) (hz : z ≠ 1) : ¬(toHecke χ).IsPower (z - 1) :=
    fun h => hz (sub_eq_zero.1 (isPower_eq_zero h))
  have d : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) {1}ᶜ := fun z hz =>
    (χ.differentiableAt_LFunction z (.inl hz)).differentiableWithinAt
  have e : L s = DirichletCharacter.LFunction χ s :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z hz => hL.analytic z (np z hz))
      (d.analyticOnNhd isOpen_ne) (isConnected_compl_singleton_of_one_lt_rank (by simp) _).2
      (z₀ := 2) (show (2 : ℂ) ≠ 1 by norm_num)
      ((continuous_re.continuousAt.eventually (lt_mem_nhds (show 1 < re 2 by simp))).mono
        fun _ l => eq_LFunction hL l) h1
  exact e ▸ ne s hs (np s h1)

/-- For a nonprincipal character the L-function has no zeros at all in `1 / 2 < re s`,
the point `s = 1` included. -/
theorem dirichlet_grh_ne_one {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (s : ℂ) (hs : 1 / 2 < s.re) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  obtain ⟨L, hL, ne⟩ := Main.hecke ℚ (toHecke χ)
  have np (z : ℂ) : ¬(toHecke χ).IsPower (z - 1) := fun h => hχ (isPower_eq_one h)
  have e : L s = DirichletCharacter.LFunction χ s :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z _ => hL.analytic z (np z))
      ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd isOpen_univ)
      isPreconnected_univ (z₀ := 2) (Set.mem_univ _)
      ((continuous_re.continuousAt.eventually (lt_mem_nhds (show 1 < re 2 by simp))).mono
        fun _ l => eq_LFunction hL l) (Set.mem_univ s)
  exact e ▸ ne s hs (np s)

#print axioms dirichlet_grh
#print axioms dirichlet_grh_ne_one
