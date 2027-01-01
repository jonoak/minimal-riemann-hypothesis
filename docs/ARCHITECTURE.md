# Architecture: a reading guide to the Riemann Hypothesis proof core

This guide maps the part of [constantterm/gln](https://github.com/constantterm/gln) (commit `9924a353b78b2920c20fdf585ae0e302d6206451`, Apache License 2.0) that reaches Mathlib's `_root_.RiemannHypothesis`.

| Item | Value |
|---|---|
| Upstream size | 129,497 Lean files, 18,202,147 lines |
| Lean toolchain | `leanprover/lean4:v4.34.1` |
| Mathlib rev | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Minimal entry `GaussianModel.Foundations.Assembly.RiemannHypothesis` | 586 files, 82,180 lines |
| Full entry `GaussianModel.Foundations.RiemannHypothesisAndCodes` | 649 files, 89,110 lines |

MIT mathematician Andrew V. Sutherland verified upstream's `comparator.json` (including `Results.riemann_hypothesis_standard_and_pairs`) across 6 independent checkers (comparator, leanchecker-paranoid, nanoda, con-leche among them), using only Lean's 3 standard axioms: `propext`, `Classical.choice`, `Quot.sound`. See [AUDIT.md](AUDIT.md) for the audit of this repository.

## How to read this guide

The kernel check is what establishes correctness. This guide explains the structure, and it was written from a reading of module signatures and import data, not from a line-by-line study of every proof. Two labels matter:

- **Formal:** a declaration, signature or import visible in the source.
- **Interpretation:** an explanation of how the mathematics plausibly works where a proof body was not inspected.

Intuitive pictures and classical analogies are always interpretation.

---

## 1. Overview

### 1.1 The one-paragraph version

A diagonalization theorem shows that two crossing bit-wires cannot be cheaply assembled from nearly planar pieces. That unavoidable crossing cost becomes a positive energy in a linear algebra with real-valued dimension. Number fields are placed inside this world using polynomial interpolation ("bubbling"), and a rescaled ultralimit produces a `Code`, which plays the role of a Frobenius. The code yields a synthetic curve, an intersection-positivity argument on that curve gives a one-sided square-root Weil bound, and analytic number theory turns the bound into the Riemann Hypothesis.

```
Stage 1  PlanarCrossing                     Seed.claim
Stage 2  Cost measures, Cube, ChargedBits   FirstChargedBitModelsExist
Stage 3  Theta, Sheaves, Places, limits     Code over a flow Z
Stage 4  Codes, Riemann-Roch, Fibres        Curve L Z
Stage 5  Graphs, Orbits                     WeilBound K
Stage 6  Hecke, Artin reciprocity           _root_.RiemannHypothesis
```

### 1.2 Why 586 files suffice, and what the other 63 add

`_root_.RiemannHypothesis` needs exactly the import closure of `Assembly/RiemannHypothesis.lean`: 586 files and 82,180 lines. The full entry `RiemannHypothesisAndCodes` (42 lines) imports five modules:

| Import | Lines | Role |
|---|---:|---|
| `Assembly.RiemannHypothesis` | 20 | The minimal route |
| `Assembly.HypothesisComparison` | 63 | Comparison of hypothesis forms (imports `CodesAnyClasses` and `Hecke.Main`) |
| `Assembly.CriticalLine` | 53 | Critical-line statement (imports `Statement.CriticalLine` and `Hecke.Main`) |
| `Assembly.GatesAndCharges` | 91 | Gate and charge packaging (imports `Statement.ChargedCategory` and `ChargedBits.Main`) |
| `Categories.Main` | 32 | Categorical results (the `Categories` folder has 53 files, 6,395 lines) |

The full closure is therefore 63 files and 6,930 lines larger. The additions are led by `Categories`, `CriticalLine`, `HypothesisComparison` and `GatesAndCharges`. Those additions support further theorems; the minimal route to `_root_.RiemannHypothesis` does not depend on them.

The longest import chain in the full closure has height 32, and the only distinct external import root is `Mathlib`.

### 1.3 Full accounting of the 649 files

All folders are under `GaussianModel.Foundations`. Counts are for the 649-file closure; a per-folder split of the 586-file closure is not given here.

| Stage | Folders (files / lines) | Files | Lines |
|---|---|---:|---:|
| 1 | `PlanarCrossing` 78 / 12,551 | 78 | 12,551 |
| 2 | `CostComplexityMeasures` 34 / 5,561; `Cube` 39 / 6,047; `ChargedBits` 24 / 3,212; `Flag` 14 / 2,185 | 111 | 17,005 |
| 3 | `Theta` 38 / 4,374; `Sheaves` 24 / 3,213; `Places` 31 / 5,086; `Ultralimits` 11 / 1,417; `Limit` 23 / 2,699; `Ideles` 13 / 2,065 | 140 | 18,854 |
| 4 | `CodesAndCurves` 18 / 1,666; `RiemannRoch` 23 / 3,202; `MovingDivisors` 17 / 2,278; `Fibres` 13 / 1,698; `Slopes` 12 / 2,298 | 83 | 11,142 |
| 5 | `Graphs` 47 / 5,739; `Orbits` 15 / 1,762 | 62 | 7,501 |
| 6 | `Hecke` 36 / 5,042; `ArtinReciprocity` 12 / 1,424 | 48 | 6,466 |
| Support and assembly | `Categories` 53 / 6,395; `CategoriesAndStructures` 21 / 3,443; `Classes` 13 / 1,704; `Sites` 8 / 1,386; `LinearAlgebra` 4 / 633; `Flow` 4 / 523; `Curve` 5 / 488; `Statement` 9 / 463; `Assembly` 5 / 321; `Defs` 4 / 193; root module 1 / 42 | 127 | 15,591 |
| **Total** | | **649** | **89,110** |

The stage boundaries are a reading aid. Lean's import graph does not respect them strictly.

---

## 2. The crown jewel: `Assembly/RiemannHypothesis.lean`

`GaussianModel/Foundations/Assembly/RiemannHypothesis.lean` is a file of about 20 lines that connects the whole engine. Its direct imports are:

- `Assembly.CurveTheorems` (94 lines)
- `PlanarCrossing.Main` (Stage 1)
- `Cube.Main` (Stage 2)
- `ChargedBits.Main` (Stage 2)
- `Theta.Main` (Stage 3)

The logical chain it assembles:

```
Seed.claim
  -> FirstChargedBitModelsExist      (crossing cost gives a continuous-rank world)
  -> CurvesHaveGraphs                (the curve theory gains graphs and positivity)
  -> Theta.weilBound K               (every number field K gets a Weil bound)
  -> (Join.weilBound ℚ).zeta         : _root_.RiemannHypothesis
```

Link by link:

1. **`Seed.claim`** is the proved form of `Seed.Claim`. It has no number theory in it.
2. **`FirstChargedBitModelsExist`** follows by `Cube.initialChargedBitModelsExist_of_seedClaim`.
3. **`CurvesHaveGraphs`** is the interface saying that the synthetic curves carry graphs of translation. Together with `CodesGiveCurves` it is what `codesGiveWeil` assumes.
4. **`Theta.weilBound K : WeilBound K`** manufactures a code for each level of `K` and feeds it to `CodesGiveWeil`.
5. **`.zeta`** applied to the bound over `ℚ` produces Mathlib's statement.

The arrows summarize the assembly and are not single function applications. In particular, `Theta.weilBound` consumes the interfaces `ChargedBitModelsExist`, `HasLimits` and `CodesGiveWeil`, so intermediate instances sit between steps 2 and 4.

The last step is visible in `Hecke/Main.lean`:

```lean
theorem dirichlet (W : WeilBound ℚ) (ψ : Statement.Hecke ℚ) : ψ.RiemannHypothesisForCharacter :=
  ψ.riemannHypothesis_of_residue_eq_zero fun _ => W.residue_eq_zero HeckeCharacters₂.residue_rat ψ le_rfl

theorem zeta (W : WeilBound ℚ) : _root_.RiemannHypothesis := HeckeCharacters₂.zeta (W.dirichlet 1)
```

The headline declaration is `GaussianFoundations.Main.riemann : _root_.RiemannHypothesis`.

---

## 3. The six stages

In each stage, "reading order" runs from definitions to the exported theorem.

### Stage 1: diagonalization on planar wire crossings

**Size:** `PlanarCrossing`, 78 files, 12,551 lines.

**Intuition.** Take two `k`-bit wires that cross. Can the resulting 4-corner tensor be approximated by a small number of networks that have almost no crossing capacity? The answer is no, and the proof is a self-reference argument of the kind used in computer science.

**Formal interfaces.**

- `crossing (2^k) (x_0, x_1, x_2, x_3) = 1` iff `x_0 = x_2 ∧ x_1 = x_3`.
- `IsThin δ k F`: 4-corner tensor networks with diagonal crossing capacity at most `2^{δk}`.
- `Seed.Claim := ¬ CrossingBuilt`: `crossing (2^k)` cannot be approximated (`nearSpan`) by at most `2^{δk}` thin or nearly planar networks.
- `Seed.claim : Claim`: the theorem.

**Proof shape.** Assume `CrossingBuilt`. Uncrossing moves, surface partitioning through Euler's formula, sorting networks, packing and ribbon cutting then compress any large counted universal system (`UniversalSystem`) into a strictly smaller counted tile set (`exists_small_agreeing_with_system`) that agrees with `S.value h x + 1/2`. Applying the universal system to itself gives the contradiction.

**Submodules and reading order.**

| Order | Module (`PlanarCrossing.`) | Lines | Topic |
|---:|---|---:|---|
| 1 | `Defs` | | `Seed.Claim` |
| 2 | `ApproximateSpans` | 237 | `nearSpan` machinery |
| 3 | `Trees.Main` | 172 | Uncrossing moves (see `Trees.Moves`) |
| 4 | `Surface.Main` | 161 | Surfaces and fillings |
| 5 | `Division.Main` | 213 | Partitioning (`Division.Euler`, `Division.Pieces`) |
| 6 | `SortingNetworks.Main`, `Circuit.Main`, `Cut.Main` | 99, 139, 122 | Routing and circuits |
| 7 | `PlanarityCertificate.Main` | 93 | Certificates |
| 8 | `UniversalSystem.Main`, `Packing.Main`, `RibbonCutting.Main`, `Drawing.Main` | 98, 121, 180, 162 | The compression toolkit |
| 9 | `Compression.Diagonal` | 91 | The diagonal step |
| 10 | `Main` | 22 | `Seed.claim` |

### Stage 2: from crossing cost to continuous rank with charged bits

**Size:** `CostComplexityMeasures`, `Cube`, `ChargedBits` and `Flag`: 111 files, 17,005 lines.

**Intuition.** If crossing wires carries an unavoidable surcharge, there is a price function on matrices that cannot vanish. Taking logarithmic volumes of that price yields an energy that is exactly linear in the number of swapped coordinates. A space with such an energy behaves like a source of many orthonormal random variables. Dimension is real valued, so the dimension of a subspace can act as a probability.

**Formal interfaces.**

- The surcharge: `theorem not_affords (h : Seed.Claim) : ∃ γ > 0, ¬ Affords Builds Thin (bitWire 0 2 * bitWire 1 3) (1 + γ)`.
- `IsComplexityMeasure`: a rank-like price closed under cheap multiplication, subadditive on direct sums. `nonempty_complexityMeasureFamily` builds a family.
- `IsVolume` and `hasVolumes`: with `Filter.hyperfilter ℕ`, there are constants with `0 < D`. The key identity `euclid` reads `∫ a in Ioi 0, vol (mergeRow A Z a) = D * Z.card`.
- `IsGate I γ`: a permutation of `β → Bool` that reads and writes only the bits in `I`.
- `Flag`: a decreasing family of subspaces with a law, meaning a random variable without a sample space.
- `Charges`: gates acting on `L`, charges `q ξ` with mean 0, `(q ξ).pair (q η) = ∑ b, ξ b * η b`, and a fourth-moment bound uniform in the number of sites.
- `theorem initialChargedBitModelsExist_of_seedClaim (seed : Seed.Claim) : FirstChargedBitModelsExist`.

**Proof chain.** A hard swap gives a nontrivial price (`swapArrayLowerBound_of_claim`, `freeMerging`, `batches_holds`, `exists_sizes`). Prices give volumes. `Volumes.fibre` produces a `Fibre`. Finally `exists_initialChargedBitModel_of_fibres` glues fibres over all finite site sets and prime sets into one `L` with `Ranked L`, `Complete L`, `Degrees L` and a `FirstWorld K L`.

**A useful audit remark.** As displayed, the zero price `c = 0` satisfies the fields of `IsComplexityMeasure`. The content therefore lives in the lower bound and in `0 < D`, not in the axioms.

**Submodules and reading order.**

| Order | Module | Lines |
|---:|---|---:|
| 1 | `Flag.Sum` (and `Flag.Defs`) | 197 |
| 2 | `CostComplexityMeasures.Main` | 29 |
| 3 | `Cube.Centre.Main` | 163 |
| 4 | `Cube.Volumes.Main` | 153 |
| 5 | `Cube.InfinitelyManySites.Main` | 193 |
| 6 | `Cube.Main` | 14 |
| 7 | `ChargedBits.Defs` | 42 |
| 8 | `ChargedBits.OperatorRelations` | 136 |
| 9 | `ChargedBits.Main` | 154 |

### Stage 3: number fields, bubbling and the fake Frobenius

**Size:** `Theta`, `Sheaves`, `Places`, `Ultralimits`, `Limit` and `Ideles`: 140 files, 18,854 lines.

**Intuition.** Interpolate polynomials at points of a number field `K`, but let each vanishing condition have fractional cost. This is the Stepanov or Guruswami-Sudan method carried into continuous rank. A fixed budget of logarithmic size limits how many primes can see a discrepancy, so a global value looks like its local cluster modulo almost every prime. Rescaling heights in a limit then turns "multiplication by a prime" into a symmetry.

**Formal interfaces.**

- `Theta.Line`: a finite set `pts ⊂ K` with a subobject `mark b` at each point.
- `rk_sections`: for large `D`, `rk = D - m * ∑ b ∈ pts, (1 - rk (mark b))`.
- `sum_drop`: `∑ p ∈ S, h * s p * log (pnorm p) * (X.drop g k p (θ p) - C * h) ≤ C * r`.
- `congruent`: small drop and share mismatch imply that whole-line and bubble values agree modulo `p` (measured by `distAt`).
- Primes enter as divisors `𝓜.div (some p)`. `Sheaf.Core` supplies integral structures, `locLen` the local torsion lengths, and `red V` reduction modulo a divisor.
- `ModelUltralimit`: ranks are kept, heights are divided by `c n`, so that `Λ.term n (A.div p) = c n • 𝓜.div (some (e p).1)`.
- `exists_code` yields a flow `Z`, a surjection `q : Onto K Z` and a `Code` with `Z.Lie`, `A.Lipschitz` and `A.Faithful`.

The theorem that closes the loop:

```lean
theorem weilBound [CodesGiveWeil] : WeilBound K := weilBound_of_flows fun N n => by
  obtain ⟨L, _, Z, q, A, lie, lip, f, ker⟩ := exists_code_of_level K n
  have := q.isMulCommutative
  exact ⟨Z, q, CodesGiveWeil.out A lie (independent_primes q _ ker) lip f, ker⟩
```

Note that this theorem is the point where Stages 4 and 5 are consumed, through `CodesGiveWeil`.

**Two meanings of "place".** `Ideles.Place K` means the primes of `K`. `L.Place` is an abstract measure space attached to the world. They are different objects.

**Submodules and reading order.**

| Order | Module | Lines |
|---:|---|---:|
| 1 | `Ideles.Main` | 161 |
| 2 | `Ultralimits.Completeness` | 135 |
| 3 | `Limit.Main` | 154 |
| 4 | `Sheaves.Main`, `Sheaves.Reduction.Main` | 12, 156 |
| 5 | `Places.Main` | 145 |
| 6 | `Theta.Marks.Main` | 106 |
| 7 | `Theta.MarkedLine.Main` | 97 |
| 8 | `Theta.Bubble.Main` | 113 |
| 9 | `Theta.Rational`, `Theta.WeilInequality` | 44, 52 |
| 10 | `Theta.Main` | 51 |

### Stage 4: from the code to a synthetic curve

**Size:** `CodesAndCurves`, `RiemannRoch`, `MovingDivisors`, `Fibres` and `Slopes`: 83 files, 11,142 lines.

**Intuition.** A curve is something with functions, divisors and a dimension count. This stage builds all three out of the code. The Riemann-Roch statement here is not the textbook formula: it says that after enough limits, enough sections exist.

**Formal interfaces.**

- The target:

  ```lean
  class RiemannRoch : Prop where
    out {Z : Flow} (F : RiemannRochFamily.Family Z) : F.Linear → Nonempty F.Solution
  ```

- `instance codesGiveCurves [RiemannRoch] : CodesGiveCurves`.
- `Curve L Z`: codes `A z` indexed by a flow, with bounded heights, `injective`, translation invariance `rk_translate` (the Frobenius-like symmetry), sections `σ`, and `exists_generic`.
- `Stage` and `Tower.exists_resolved`: finite certificates and their limit.
- `Sections.generation`: the Riemann-Roch-type inequality.
- `VanLaws.rk_eq`: `rk (σ.van k J) = max (k - ∫ v, J v) 0`.
- `Fibres.inst`: `enough_sections`, `chinese_remainders`, `exists_near_recurrence`, `isolation`.

**Submodules and reading order.**

| Order | Module | Lines |
|---:|---|---:|
| 1 | `Slopes.TensorSlopes02` | 175 |
| 2 | `CodesAndCurves.Main` | 57 |
| 3 | `CodesAndCurves.CodesAnyClasses` | 177 |
| 4 | `RiemannRoch.Main` | 107 |
| 5 | `MovingDivisors.Construction`, `GenericPoint`, `ThinLayers` | 134, 154, 194 |
| 6 | `MovingDivisors.Main` | 25 |
| 7 | `Fibres.Overlap`, `Fibres.BoundedWidth` | 182, 157 |
| 8 | `Fibres.Main` | 117 |

### Stage 5: Castelnuovo-Severi positivity and the square-root bound

**Size:** `Graphs` and `Orbits`: 62 files, 7,501 lines.

**Intuition.** Draw the graph of "translate by the flow". Each periodic return is a crossing of two graphs. If there were too many crossings, a section would have to satisfy more vanishing conditions than the dimension of its space allows. The primes are among the periodic orbits, so they cannot exceed the budget either.

**Formal interfaces.**

- `(Graphs.nonempty c).some`: graphs with `meet`, `drift` and `modulus`.
- `drift_le_mul`: `c.drift c.B c.B h ≤ C * h` (Lipschitz control).
- Castelnuovo-type height bound: `(w - ∫ σ, ψ σ) * ∫ σ, Z.exp σ * ψ σ ≤ ht (c.K k ψ ⊓ c.σ.T k w)`.
- An intersection form `Λ` with `Settled.smul` and `Settled.adj`.
- The endpoint:

  ```lean
  theorem IsBump.orbits_le (b : c.IsBump ψ) (lip : c.Lipschitz) : ∃ C, ∀ᶠ z in comap Z.pos atTop,
      ∃ t ≤ (∫ σ, ψ σ) ^ 2 * Z.exp z + C * √(Z.exp z), HasSum (fun γ : c.Orbit => Z.pos γ.period * corr ψ (γ.period * z⁻¹)) t
  ```

- `exists_orbit`: all but finitely many primes `p` satisfy `π.cls p = γ.period ^ k` for some orbit `γ`.
- `IsBump.weil`: combines `(b.crossings lip).primes_le` with `exists_orbit`.

**Submodules and reading order.**

| Order | Module | Lines |
|---:|---|---:|
| 1 | `Graphs.Basic` | 65 |
| 2 | `Graphs.TranslationDegree` | 179 |
| 3 | `Graphs.Thickness` | 14 |
| 4 | `Graphs.Heights.Main` | 29 |
| 5 | `Graphs.Boxes.Castelnuovo`, then `Graphs.Boxes.Main` | Main: 112 |
| 6 | `Graphs.Main` | 35 |
| 7 | `Orbits.Main` | 17 |

### Stage 6: from the Weil bound to the zeros

**Size:** `Hecke` and `ArtinReciprocity`: 48 files, 6,466 lines. `Assembly` adds 5 files, 321 lines.

**Intuition.** The bound says there are never too many primes near `x`, up to an error of size `√x`. A function of fixed sign has its first singularity on the real axis (Landau). So once real zeros are excluded, no complex zero can lie to the right of `1/2`, and the functional equation handles the left side.

**Formal interfaces.** For a number field `K`:

```lean
def WeilBound : Prop := ∀ (χ : Class K →ₜ* Circle) (ε : ℝ), 0 < ε → ∃ f : Class K → ℝ,
  Continuous f ∧ HasCompactSupport f ∧ 0 ≤ f ∧ f ≠ 0 ∧ (∀ u, f u ≠ 0 → ‖(χ u : ℂ) - 1‖ < ε ∧ |pos u| < ε) ∧
    ∃ C y : ℝ, ∀ z, y ≤ pos z → ∑' v : DegOne K, Real.log (pnorm v.1) * f (primeClass v.1 * z⁻¹) ≤
      Real.exp (pos z) * (∫ u, Real.exp (pos u) * f u) + C * Real.exp (pos z / 2)
```

Here `Class K` is the idele class group, `DegOne K` the places of prime norm, and `x = e^(pos z)`, so `exp (pos z / 2)` is `√x`. The definition is not satisfied by a zero test function, since it demands `f ≠ 0` and `0 ≤ f`.

Other key declarations:

- `W.residue_eq_zero`, `HeckeCharacters₂.residue_rat`, `riemannHypothesis_of_residue_eq_zero`.
- `HeckeCharacters₂.zeta`: from the character statement to Mathlib's.
- `exists_poles_cyclic`, `residue_subfield`, `riemannHypothesis : Statement.RiemannHypothesis`.
- `Artin.Reciprocity`: characters of cyclic `K/F` become Hecke characters of `F`.

**Submodules and reading order.**

| Order | Module | Lines |
|---:|---|---:|
| 1 | `Statement.HeckeRiemannHypothesis` | 50 |
| 2 | `ArtinReciprocity.Main` | 62 |
| 3 | `Hecke.LFunctions.PrimeSums` | 109 |
| 4 | `Hecke.AverageLowerBound` | 249 |
| 5 | `Hecke.Equidistribution` | 150 |
| 6 | `Hecke.Zeta`, `Hecke.RealZeros` | RealZeros: 71 |
| 7 | `Hecke.Main` | 30 |
| 8 | `Assembly.RiemannHypothesis` | 20 |

---

## 4. Two questions every mathematician asks

### 4.1 How can a diagonalization produce a square-root bound?

It does not do so alone. The work is split between two independent mechanisms.

**The diagonalization supplies non-degeneracy.** `Seed.claim` carries no exponent `1/2`. Its output is qualitative: some `γ > 0` of surcharge, which becomes some `D > 0` of energy. Without it the constructed world could be degenerate (all pairings zero), and every later inequality would be empty. With it, there are genuinely independent charges, and dimension counting has content.

**Positivity supplies the square root.** The exponent comes from the quadratic structure of Stage 5, as in the classical proof for curves over finite fields:

- The intersection form scales quadratically (`Settled.smul`: `Λ` scales by `a ^ 2`).
- The main term appears as a square, `(∫ σ, ψ σ) ^ 2 * Z.exp z`.
- Lipschitz drift (`drift_le_mul`) makes the cost of resolution linear in a free scale.

*Interpretation:* an error of the form `A/h + B·h`, optimized over the free scale `h`, is minimized at `2√(AB)`. With one of `A`, `B` of size `x = e^z`, this gives `√x`. The step that actually produces the root lies inside `b.crossings lip`, whose body was not inspected for this guide. Readers who want to check the mechanism should start there, then read `Graphs.Boxes.Castelnuovo`.

So the diagonalization makes the geometry exist, and the geometry's positivity makes the bound sharp.

### 4.2 How does a one-sided bound rule out real zeros in (1/2, 1)?

**The difficulty.** A real zero `σ` contributes roughly `-x^σ/σ` to the prime count. That is a shortage of primes, and an upper bound permits shortages. Extra input is required.

**Over `ℚ`.** The input is that `ζ` itself has no zero on `(1/2, 1)`, supplied formally by `HeckeCharacters₂.residue_rat`. Classically this follows from the alternating (eta) series: `η(s) = (1 - 2^{1-s}) ζ(s)`, and

```
Γ(s) η(s) = ∫₀^∞ x^{s-1} / (e^x + 1) dx > 0      (s > 0)
```

The integrand is positive and `1 - 2^{1-s} < 0` on `(0, 1)`, so `ζ(s) < 0` there. For the Riemann zeta function, this together with `WeilBound ℚ` is all that is needed: `W.dirichlet 1` followed by `HeckeCharacters₂.zeta`.

**Over a general number field.** There is no such positive integral to lean on directly, so the argument goes through Galois theory. The formal signatures are:

```lean
theorem exists_poles_cyclic [IsGalois F K] [IsCyclic Gal(K/F)] (g : Gal(K/F)) : ∃ r, Poles (frobWeight (K := ...
theorem residue_subfield [IsGalois ℚ K] (σ : ℝ) (mem : σ ∈ Ioo (1 / 2) 1) : (1 : Hecke F).residue σ = 0
theorem riemannHypothesis : Statement.RiemannHypothesis
```

*Interpretation* of how these fit together (the signature of the first is abbreviated above, and the proof bodies were not inspected):

1. Take `K/ℚ` Galois and suppose something vanishes at a real `σ` in `(1/2, 1)`; consider the largest such point.
2. For each `g` in `Gal(K/ℚ)`, let `F` be the fixed field of `⟨g⟩`. Then `K/F` is cyclic, and Artin reciprocity identifies its characters with Hecke characters of `F`.
3. The Weil bound over `F` caps the primes with Frobenius `g`. Landau positivity turns this cap into a sign condition `a(g) ≥ 0` on a class function `a` built from the orders of vanishing at `σ`.
4. The average of `a` over the group is the order of `ζ` over `ℚ` at `σ`, which is zero.
5. Nonnegative numbers with average zero all vanish. Hence `a ≡ 0`, and no subfield's zeta function vanishes at `σ`.

In words: a shortage in one Frobenius class would have to be repaid as a surplus in another, because the total over `ℚ` has no shortage, and a surplus is exactly what the upper bound forbids.

---

## 5. Suggested reading paths

- **Shortest tour:** `Assembly/RiemannHypothesis.lean`, then `Hecke/Main.lean`, `Theta/Main.lean`, `PlanarCrossing/Defs.lean`.
- **Skeptical auditor:** confirm the final type is Mathlib's `_root_.RiemannHypothesis`; read `Seed.Claim`; then audit `CodesGiveWeil`, `Graphs.Boxes.Castelnuovo` and `b.crossings`.
- **Number theorist:** Stage 6, then Stage 5, then backwards.
- **Complexity theorist:** Stage 1, then `not_affords` and Stage 2.

Places where Lean's conventions for default values deserve a look: `drift` uses `Classical.epsilon`, `Λ` is a real supremum, and `hull` is a real infimum. Each needs its existence or boundedness lemma. The kernel check guarantees that the proofs are valid for the definitions as written, so this is a question of understanding what the intermediate objects mean.
