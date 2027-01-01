/-
Unfolded restatement of `¬ GaussianFoundations.Seed.CrossingBuilt`, with sanity checks
on the definitions. See `docs/PLANAR_CROSSING_STUDY.md`.
-/
import GaussianModel.Foundations.PlanarCrossing.Main

open GaussianFoundations.Seed

namespace PlanarCrossingCheck

/-- Sanity check: the crossing itself is a square network. All four side bonds are trivial
and both diagonal bonds carry the full `N` values. -/
theorem crossing_isSquare (N : ℕ) : IsSquare 1 1 1 1 N N (crossing N) := by
  refine ⟨fun x _ _ p => decide (p = x), fun x _ _ q => decide (q = x),
    fun x _ _ p => decide (p = x), fun x _ _ q => decide (q = x), fun x => ?_⟩
  simp [crossing, ite_and, eq_comm]

/-- Hence the crossing is thin once `δ ≥ 1`: the theorem is only about small `δ`. -/
theorem crossing_isThin {δ : ℝ} (hδ : 1 ≤ δ) (k : ℕ) : IsThin δ k (crossing (2 ^ k)) := by
  have one : ∀ e : ℝ, 0 ≤ e → ((1 : ℕ) : ℝ) ≤ 2 ^ (e * k) := fun e he => by
    rw [Nat.cast_one]
    exact Real.one_le_rpow one_le_two (mul_nonneg he k.cast_nonneg)
  have full : ((2 ^ k : ℕ) : ℝ) ≤ 2 ^ (δ * k) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two
      (le_mul_of_one_le_left k.cast_nonneg hδ)
  exact ⟨0, 1, 1, 1, 1, 2 ^ k, 2 ^ k, le_rfl, zero_le_one, crossing_isSquare _,
    one _ (by linarith), one _ (by linarith), one _ (by linarith), one _ (by linarith),
    full, full⟩

/-- The theorem with every quantifier visible. There are `0 < δ < 1` and `0 < C` such that
for arbitrarily large `k`, no family of at most `2 ^ (δ k)` thin networks has
`crossing (2 ^ k)` in the rational span of the integer tensors lying within `2 ^ (-(C k))`
of the family's real span. -/
theorem crossing_not_built :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ k₀ : ℕ, ∃ k ≥ k₀,
      ∀ 𝓕 : Finset ((Fin 4 → Fin (2 ^ k)) → ℤ),
        (𝓕.card : ℝ) ≤ 2 ^ (δ * k) → (∀ F ∈ 𝓕, IsThin δ k F) →
          ofInt ℚ (crossing (2 ^ k)) ∉ nearSpan ℚ (2 ^ (-(C * k))) 𝓕 := by
  have h : ¬ CrossingBuilt := claim
  simp only [CrossingBuilt, not_forall, Filter.not_eventually, Filter.frequently_atTop] at h
  obtain ⟨δ, hδ, C, h⟩ := h
  refine ⟨δ, hδ, ?_, max C 1, lt_max_of_lt_right one_pos, fun k₀ => ?_⟩
  · by_contra h1
    rw [not_lt] at h1
    obtain ⟨k, -, hk⟩ := h 0
    refine hk ⟨{crossing (2 ^ k)}, ?_, ?_, ?_⟩
    · rw [Finset.card_singleton, Nat.cast_one]
      exact Real.one_le_rpow one_le_two (mul_nonneg hδ.le k.cast_nonneg)
    · simpa using crossing_isThin h1 k
    · exact mem_nearSpan (by positivity) (Finset.mem_singleton_self _)
  · obtain ⟨k, hk, hno⟩ := h k₀
    refine ⟨k, hk, fun 𝓕 hcard hthin hmem => hno ⟨𝓕, hcard, hthin, ?_⟩⟩
    refine nearSpan_mono ?_ (Finset.Subset.refl 𝓕) hmem
    exact Real.rpow_le_rpow_of_exponent_le one_le_two
      (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left _ _) k.cast_nonneg))

/-- The same statement with complex coefficients. -/
theorem crossing_not_built_complex :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ k₀ : ℕ, ∃ k ≥ k₀,
      ∀ 𝓕 : Finset ((Fin 4 → Fin (2 ^ k)) → ℤ),
        (𝓕.card : ℝ) ≤ 2 ^ (δ * k) → (∀ F ∈ 𝓕, IsThin δ k F) →
          ofInt ℂ (crossing (2 ^ k)) ∉ nearSpan ℂ (2 ^ (-(C * k))) 𝓕 := by
  obtain ⟨δ, hδ, hδ1, C, hC, h⟩ := crossing_not_built
  refine ⟨δ, hδ, hδ1, C, hC, fun k₀ => ?_⟩
  obtain ⟨k, hk, hno⟩ := h k₀
  exact ⟨k, hk, fun 𝓕 hcard hthin hmem =>
    hno 𝓕 hcard hthin (ofInt_mem_nearSpan.1 hmem)⟩

end PlanarCrossingCheck

#print axioms PlanarCrossingCheck.crossing_isSquare
#print axioms PlanarCrossingCheck.crossing_isThin
#print axioms PlanarCrossingCheck.crossing_not_built
#print axioms PlanarCrossingCheck.crossing_not_built_complex
