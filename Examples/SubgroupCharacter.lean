import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Examples.DirichletGRH

/-!
# A nontrivial character that is trivial on a proper subgroup

For a proper subgroup `H` of `(ZMod n)ˣ` there is a nontrivial Dirichlet character mod `n`
that is `1` on `H`, and its L-function has no zero with real part above `1 / 2`.
-/

namespace SubgroupCharacter

/-- A proper subgroup of `(ZMod n)ˣ` is killed by some nontrivial Dirichlet character. -/
theorem exists_character {n : ℕ} [NeZero n] (H : Subgroup (ZMod n)ˣ) (hH : H ≠ ⊤) :
    ∃ χ : DirichletCharacter ℂ n, χ ≠ 1 ∧ ∀ x ∈ H, χ (x : ZMod n) = 1 := by
  obtain ⟨x, hx⟩ : ∃ x, x ∉ H := by
    by_contra! h
    exact hH ((Subgroup.eq_top_iff' H).2 h)
  rw [← CommGroup.forall_monoidHom_apply_eq_one_iff ℂ H x] at hx
  push Not at hx
  obtain ⟨φ, hφ, hne⟩ := hx
  refine ⟨MulChar.ofUnitHom φ, fun h => hne (Units.ext ?_), fun y hy => ?_⟩
  · rw [← MulChar.ofUnitHom_coe, h, MulChar.one_apply_coe, Units.val_one]
  · rw [MulChar.ofUnitHom_coe, hφ y hy, Units.val_one]

/-- The same character, with the zero-free half plane of its L-function. -/
theorem exists_character_LFunction_ne_zero {n : ℕ} [NeZero n]
    (H : Subgroup (ZMod n)ˣ) (hH : H ≠ ⊤) :
    ∃ χ : DirichletCharacter ℂ n, χ ≠ 1 ∧ (∀ x ∈ H, χ (x : ZMod n) = 1) ∧
      ∀ s : ℂ, 1 / 2 < s.re → DirichletCharacter.LFunction χ s ≠ 0 := by
  obtain ⟨χ, h1, h2⟩ := exists_character H hH
  exact ⟨χ, h1, h2, fun s hs => _root_.dirichlet_grh_ne_one h1 s hs⟩

end SubgroupCharacter

#print axioms SubgroupCharacter.exists_character
#print axioms SubgroupCharacter.exists_character_LFunction_ne_zero
