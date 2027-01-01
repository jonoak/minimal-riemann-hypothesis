# minimal-riemann-hypothesis

**A standalone Lean 4 core for `_root_.RiemannHypothesis` and Hecke GRH, extracted from [constantterm/gln](https://github.com/constantterm/gln): 586 files for the minimal entry, 649 for the full Foundations entry.**

**Video walkthrough (21 min):** [We Opened the 18-Million-Line Riemann Hypothesis Proof](https://youtu.be/dQ7SHth0qjs) on Folded Vector. | **Live explorer:** [Interactive 649-file dependency graph](https://jonoak.github.io/minimal-riemann-hypothesis/)

This repository isolates the import closure behind Mathlib's standard `_root_.RiemannHypothesis` declaration, together with the generalized Riemann hypothesis for Hecke L-functions, from the much larger `constantterm/gln` repository. The only external dependency of the 649-file closure is Mathlib. The argument starts from a diagonalization theorem about planar wire crossings, builds a continuous-rank geometry from the resulting crossing cost, constructs a synthetic curve over number fields, derives a one-sided square-root Weil bound from intersection positivity, and finishes with Landau positivity and Galois bookkeeping.

## Size reduction

| Target | Entry module | Lean files | Lean lines | Share of upstream (files / lines) |
|---|---|---:|---:|---:|
| Upstream `constantterm/gln` | whole repository | 129,497 | 18,202,147 | 100% / 100% |
| `MinimalRH` | `GaussianModel.Foundations.Assembly.RiemannHypothesis` | 586 | 82,180 | about 0.45% / 0.45% |
| `Verify` | `GaussianModel.Foundations.RiemannHypothesisAndCodes` | 649 | 89,110 | about 0.50% / 0.49% |

## Quick start

```bash
git clone https://github.com/jonoak/minimal-riemann-hypothesis.git minimal-riemann-hypothesis
cd minimal-riemann-hypothesis
lake exe cache get
./scripts/verify.sh
lake build
```

Pinned versions:

- Lean toolchain: `leanprover/lean4:v4.34.1`
- Mathlib revision: `d13f23b723b8a846827a245b89c10fc7d3f11612`
- Upstream commit: `9924a353b78b2920c20fdf585ae0e302d6206451`

## Measured build and kernel verification

### Local build of this extraction

| Measurement | Value |
|---|---|
| Build time, `MinimalRH` | 35m 34s (2,134 s wall clock on a 14-core Linux VM, after Mathlib cache) |
| Build time, total | 40m 09s (2,409 s total: 35m 34s `MinimalRH` + 4m 35s incremental `Verify` and `Examples.SmokeCheck`) |
| Peak RAM | 6.62 GiB peak single-process RSS (`6,940,224 KB` via `/usr/bin/time -v` on a 19 GiB RAM VM) |

`#print axioms` output:

```text
'minimal_riemann_hypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
'riemann_hypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
'hecke_riemann_hypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
'critical_strip_zeros_on_half_line' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Independent verification of upstream

MIT mathematician Andrew V. Sutherland verified the `comparator.json` of `constantterm/gln` ([independent verification notes](https://math.mit.edu/~drew/gln/)), which includes `Results.riemann_hypothesis_standard_and_pairs`, across 6 independent checkers (including `comparator`, `leanchecker-paranoid`, `nanoda`, and `con-leche`). Only Lean's 3 standard axioms were used: `propext`, `Classical.choice`, `Quot.sound`.

That verification applies to the upstream repository. The measurements above are the local check of this extraction.

### Static scan of the 649-file closure

| Construct | Count |
|---|---:|
| `sorry`, `admit`, `axiom`, `native_decide` | 0 |
| `implemented_by`, `extern`, `unsafe`, `partial` | 0 |
| `skipKernelTC`, `addDeclWithoutChecking`, `run_cmd`, `elab`, `elab_rules` | 0 |
| Local tactic macros/syntax (`9 macro`, `3 syntax`, `3 macro_rules`) | 12 |

No file in the closure locally redefines `_root_.RiemannHypothesis`. See [docs/AUDIT.md](docs/AUDIT.md).

## The crown jewel

The main theorem is `GaussianFoundations.Main.riemann : _root_.RiemannHypothesis`, reached through `GaussianModel/Foundations/Assembly/RiemannHypothesis.lean` (20 lines verbatim):

```lean
import GaussianModel.Foundations.Assembly.CurveTheorems
import GaussianModel.Foundations.PlanarCrossing.Main
import GaussianModel.Foundations.Cube.Main
import GaussianModel.Foundations.ChargedBits.Main
import GaussianModel.Foundations.Theta.Main
import GaussianModel.Foundations.MovingDivisors.Main
import GaussianModel.Foundations.Fibres.Main
import GaussianModel.Foundations.Graphs.Main
import GaussianModel.Foundations.Hecke.Main
import GaussianModel.Foundations.CategoriesAndStructures.Example

namespace GaussianFoundations

instance : FirstChargedBitModelsExist := Cube.initialChargedBitModelsExist_of_seedClaim Seed.claim

instance : CurvesHaveGraphs := ⟨fun _ => ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩⟩

theorem Join.weilBound (K : Type) [Field K] [NumberField K] : WeilBound K := Theta.weilBound K

end GaussianFoundations
```

## Six-stage architecture

| Stage | Components | Files | Lines | What it delivers |
|---|---|---:|---:|---|
| 1. Planar crossing diagonalization | `PlanarCrossing` | 78 | 12,551 | `Seed.claim : Claim`: crossing wires cannot be compressed into thin, nearly planar networks |
| 2. Continuous-rank space | `CostComplexityMeasures`, `Cube`, `ChargedBits`, `Flag` | 111 | 17,005 | Crossing cost becomes a continuous-rank geometry with charged bits |
| 3. Fake Frobenius | `Theta`, `Sheaves`, `Places`, `Ultralimits` | 135 | 18,385 | Number-field primes enter through polynomial "bubbling", producing a `Code` |
| 4. Synthetic curve | `CodesAndCurves`, `RiemannRoch`, `Slopes`, `MovingDivisors`, `Fibres` | 98 | 13,569 | `codesGiveCurves` turns the `Code` into a `Curve L Z` |
| 5. Intersection positivity | `Graphs`, `Orbits` | 62 | 7,501 | `Theta.weilBound K : WeilBound K`, a one-sided square-root bound |
| 6. Landau and Galois | `Hecke`, `ArtinReciprocity`, `Assembly` | 66 | 6,466 | `_root_.RiemannHypothesis` and Hecke GRH |

The six stage groupings account for 550 files and 75,477 lines of the 649-file, 89,110-line closure. See [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md) for the full walkthrough.

## Repository layout

```text
GaussianModel/Foundations/   Upstream Lean files, verbatim and unmodified
MinimalRH.lean               Minimal entry point (586 files)
Verify.lean                  Full Foundations entry point (649 files)
PlanarCrossingOnly.lean      Standalone PlanarCrossing entry point (78 files)
Examples.lean                Aggregator importing downstream proofs
Examples/                    Downstream proofs (DirichletGRH, PrimesInAP, AnalyticConsequences, DedekindAndMobius, ArtinKummerGRH, MillerPrimality, PlanarCrossingCheck, SmokeCheck)
gpu-lab/                     AMD MI300X GPU benchmarks (PlanarCrossing tensor SVD/fits, Miller/Wieferich/Hall/Primes-in-AP HIP kernels, plots & telemetry)
lakefile.toml                Lake configuration
scripts/                     Audit and slicing scripts
docs/                        Documentation and interactive explorer
NOTICE                       Attribution
```

## Documentation

- [Architecture](docs/ARCHITECTURE.md)
- [Audit](docs/AUDIT.md)
- [Multi-kernel verification report](docs/MULTI_KERNEL_REPORT.md) (`leanchecker --fresh` and Rust `nanoda`)
- [Other verified `gln` conjecture slices](docs/GLN_SLICES_REPORT.md) (Resolution of Singularities, ABC, Arthur-Ramanujan, Grothendieck-Katz p-curvature, Fontaine-Mazur DeRham, Mumford-Tate)
- [MI300X GPU Mathematical Compute Lab](gpu-lab/GPU_LAB_REPORT.md) (`PlanarCrossing` tensor networks, 948M/s Miller witness + Wieferich HIP kernels, 216B/s Hall near-miss + primes-in-AP sweeps, plots & telemetry)
- [Planar crossing](docs/PLANAR_CROSSING.md) and [standalone study](docs/PLANAR_CROSSING_STUDY.md)
- [Downstream ideas](docs/DOWNSTREAM_IDEAS.md)
- [Interactive dependency explorer (live)](https://jonoak.github.io/minimal-riemann-hypothesis/) (source: [docs/index.html](docs/index.html))

## Companion repositories

- [minimal-abc-conjecture](https://github.com/jonoak/minimal-abc-conjecture) - standalone ABC slice + `abc_textbook` bridge + 16 Rust-`nanoda`-verified unconditional theorems (asymptotic FLT, Fermat-Catalan, Beal finiteness, non-Wieferich primes in every base, Pillai, Hall, consecutive powerful triples, Szpiro, Granville cubic radical, Mordell finiteness)
- [minimal-resolution-of-singularities](https://github.com/jonoak/minimal-resolution-of-singularities) - standalone 498-file characteristic-zero Resolution of Singularities slice (Rust `nanoda` verified)

## License and attribution

The Lean files under `GaussianModel/Foundations/` come from [constantterm/gln](https://github.com/constantterm/gln) at commit `9924a353b78b2920c20fdf585ae0e302d6206451` and are licensed under the Apache License 2.0. They are included verbatim and unmodified. See [NOTICE](NOTICE) for details of what is upstream and what is new here.
