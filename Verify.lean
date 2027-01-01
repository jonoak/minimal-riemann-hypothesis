import GaussianModel.Foundations.RiemannHypothesisAndCodes

/-- Mathlib's `_root_.RiemannHypothesis` from the 649-file Foundations entry point. -/
theorem riemann_hypothesis : _root_.RiemannHypothesis :=
  GaussianFoundations.Main.riemann

/-- Generalized Riemann Hypothesis for Hecke L-functions over all number fields. -/
theorem hecke_riemann_hypothesis : GaussianFoundations.Statement.RiemannHypothesis :=
  GaussianFoundations.Main.hecke

#print axioms riemann_hypothesis
#print axioms hecke_riemann_hypothesis
