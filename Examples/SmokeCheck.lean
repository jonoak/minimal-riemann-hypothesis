import MinimalRH

/-- Every zero of `riemannZeta` in the open critical strip `0 < Re(s) < 1`
lies on the critical line `Re(s) = 1 / 2`. -/
theorem critical_strip_zeros_on_half_line (s : ℂ)
    (hz : riemannZeta s = 0) (h0 : 0 < s.re) (h1 : s.re < 1) :
    s.re = 1 / 2 := by
  refine minimal_riemann_hypothesis s hz ?_ ?_
  · rintro ⟨n, rfl⟩
    have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    linarith
  · rintro rfl
    norm_num at h1

#print axioms critical_strip_zeros_on_half_line
