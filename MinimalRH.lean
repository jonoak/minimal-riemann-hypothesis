import GaussianModel.Foundations.Assembly.RiemannHypothesis

/-- Unconditional proof of Mathlib's `_root_.RiemannHypothesis`, extracted from
the 586-file (`82,180`-line) minimal dependency closure of
`GaussianModel.Foundations.Assembly.RiemannHypothesis` in `constantterm/gln`. -/
theorem minimal_riemann_hypothesis : _root_.RiemannHypothesis :=
  (GaussianFoundations.Join.weilBound ℚ).zeta

#print axioms minimal_riemann_hypothesis
