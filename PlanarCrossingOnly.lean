/-
Standalone entry point for Stage 1: planar wire crossings.
Imports only `GaussianModel.Foundations.PlanarCrossing.Main` (and, through it, Mathlib).
See `docs/PLANAR_CROSSING_STUDY.md`.
-/
import GaussianModel.Foundations.PlanarCrossing.Main

/-- The crossing tensor cannot be built from few thin square networks:
`¬ GaussianFoundations.Seed.CrossingBuilt`. -/
theorem planar_crossing_impossible : GaussianFoundations.Seed.Claim :=
  GaussianFoundations.Seed.claim

#print axioms planar_crossing_impossible
