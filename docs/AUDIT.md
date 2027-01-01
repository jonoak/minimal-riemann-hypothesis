# Verification and Audit Report

Audit date: 2026-12-31

## 1. Scope and provenance

| Item | Value |
| --- | --- |
| Source repository | https://github.com/constantterm/gln |
| Upstream commit | `9924a353b78b2920c20fdf585ae0e302d6206451` |
| Upstream license | Apache License 2.0 |
| Upstream size | 129,497 Lean files, 18,202,147 lines |
| Lean toolchain | `leanprover/lean4:v4.34.1` |
| Mathlib revision | `d13f23b723b8a846827a245b89c10fc7d3f11612` |

| Entry module | Closure files | Closure lines |
| --- | --- | --- |
| `GaussianModel.Foundations.Assembly.RiemannHypothesis` (MinimalRH) | 586 | 82,180 |
| `GaussianModel.Foundations.RiemannHypothesisAndCodes` (full Foundations) | 649 | 89,110 |

This report draws on three kinds of evidence, which should be read separately:

1. A static audit and source review of the 649-file upstream closure (sections 2 to 5).
2. A local Lean 4 kernel build of this repository (section 6).
3. An independent kernel verification of the upstream repository by a third party (section 7).

## 2. Static escape-hatch results (649 files, 89,110 lines)

| Construct | Hits |
| --- | --- |
| `sorry` | 0 |
| `admit` | 0 |
| `axiom` | 0 |
| `native_decide` | 0 |
| `implemented_by` | 0 |
| `extern` | 0 |
| `unsafe` | 0 |
| `partial` | 0 |
| `skipKernelTC` | 0 |
| `addDeclWithoutChecking` | 0 |
| `run_cmd` | 0 |
| `elab` | 0 |
| `elab_rules` | 0 |

The `macro` / `macro_rules` / `syntax` category contains 12 local tactic declarations (`9 macro` + `3 syntax` with `3 macro_rules`): `same_coordinates`, `in_class`, `off_sites`, `fresh`, `easy_short`, `easy_step`, `apart`, `indep`, `in_families`, `easy_hyp`, `easy_fixed`, and `easy`. These are ordinary proof-script shorthand whose generated proof terms are still fully checked by the kernel.

Method and limits:

- These figures come from the original audit scan, which removed `--` line comments before matching. The standalone tool `scripts/audit_escapes.py` additionally handles nested block comments and string literals. Run it (section 8) to reproduce the figures with that tool.
- The scan covers the local closure only. It does not scan Mathlib or other external dependencies.
- A textual scan cannot establish soundness by itself. The kernel-level statement is the `#print axioms` output.

## 3. Bridge to Mathlib's `_root_.RiemannHypothesis`

File: `GaussianModel/Foundations/Hecke/Zeta.lean`

- No local redefinition of `_root_.RiemannHypothesis` exists anywhere in the 649 files. The only similarly named declaration is `Statement.RiemannHypothesis`, which is the statement for Hecke characters.
- `HeckeCharacters₂.zeta` connects `(1 : Hecke ℚ).RiemannHypothesisForCharacter` directly to Mathlib's definitions and lemmas:
  - `riemannZeta`
  - `completedRiemannZeta_one_sub`
  - `Gammaℝ_eq_zero_iff`
  - `zeta_eq_tsum_one_div_nat_cpow`
- The upstream theorem `Results.riemann_hypothesis_standard_and_pairs` includes `_root_.RiemannHypothesis` as an unconditional conjunct.

The consequence is that the final statement is Mathlib's own proposition, so its meaning does not depend on a definition introduced by this development.

## 4. Real zeros in (1/2, 1)

Files: `GaussianModel/Foundations/Hecke/Zeta.lean` and `GaussianModel/Foundations/Hecke/RealZeros.lean`

**Over ℚ.** `residue_rat` proves, in 25 elementary lines, that `ζ(σ)` has no real zeros in `(1/2, 1)`. It uses the alternating Dirichlet eta integral:

```text
(1 - 2 * 2^(-s)) * riemannZeta s = s * ∫_U e^{-sx} dx > 0
```

Since the left side is positive, `riemannZeta s` cannot vanish there.

**Over a general number field F.** `residue_subfield` uses cyclic `Artin.Reciprocity` together with Galois averaging over `Gal(K/ℚ)`. A prime shortage in any Frobenius class would force an offsetting surplus in another class, which contradicts the one-sided Weil upper bound.

## 5. Diagonalization in PlanarCrossing

File: `GaussianModel/Foundations/PlanarCrossing/Compression/Diagonal.lean`

The theorem `claim_of` was reviewed against the source. Its argument is:

1. Assume `hX : CrossingBuilt`.
2. Compress a universal system `U` with `half = true` (offset `+ 1/2`) into `P₁`.
3. Narrow to `S`.
4. Compress with `half = false` (offset `+ 0`) into `P₂`.
5. Feed `P₂` to `U`, obtaining `x` with `P₂.value = U.value`.
6. This yields `|z + z' + 1/2| ≤ 2/5` for integers `z` and `z'`.
7. The bound gives `z + z' < 0 < z + z' + 1`. No integer lies strictly between -1 and 0, and `omega` closes the contradiction.

## 6. Local Lean 4 kernel build

Targets measured here: `MinimalRH`, `Verify`, `Examples.SmokeCheck`. `scripts/verify.sh` now also checks `PlanarCrossingOnly` and every other file under `Examples/`.

| Measurement | Value |
| --- | --- |
| Build time (MinimalRH) | 35m 34s (2,134 s wall clock on a 14-core Linux VM, after Mathlib cache) |
| Build time (total) | 40m 09s (2,409 s total: 35m 34s `MinimalRH` + 4m 35s incremental `Verify` and `Examples.SmokeCheck`) |
| Peak RAM | 6.62 GiB peak single-process RSS (`6,940,224 KB` via `/usr/bin/time -v` on a 19 GiB RAM VM; `Verify` incremental: 6.19 GiB) |

`#print axioms` output:

```text
'minimal_riemann_hypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
'riemann_hypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
'hecke_riemann_hypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
'critical_strip_zeros_on_half_line' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Acceptance criterion: every reported axiom set must be a subset of `{propext, Classical.choice, Quot.sound}`, which are Lean's 3 standard axioms. Any occurrence of `sorryAx` or of a custom axiom is a failure.

## 7. Independent verification by MIT's Andrew V. Sutherland

MIT mathematician Andrew V. Sutherland verified the `comparator.json` of `constantterm/gln`, which includes `Results.riemann_hypothesis_standard_and_pairs`, on Dec 30, 2026. The verification used 6 independent checkers, among them:

- `comparator` (result: "Your solution is okay!")
- `leanchecker-paranoid`
- `nanoda`
- `con-leche`

It reported only Lean's 3 standard axioms: `propext`, `Classical.choice`, `Quot.sound`.

This verification applies to the upstream repository. It was not a run against this extracted repository, whose own evidence is the build in section 6.

## 8. Reproducing the audit from upstream

Requirements: `git`, Python 3.10+, and `elan` (which provides `lake` and `lean`). Run these commands from the root of this repository.

**Step 1: fetch the pinned upstream commit.**

```bash
git clone https://github.com/constantterm/gln ../gln
git -C ../gln checkout 9924a353b78b2920c20fdf585ae0e302d6206451
```

**Step 2: compute and copy the closures.**

```bash
python3 scripts/extract_closure.py --repo ../gln \
  --entry GaussianModel.Foundations.Assembly.RiemannHypothesis --stats-only

python3 scripts/extract_closure.py --repo ../gln \
  --entry GaussianModel.Foundations.RiemannHypothesisAndCodes \
  --out ../gln-closure --manifest-json ../gln-closure/closure.json
```

Expected: 586 files and 82,180 lines for the first command, 649 files and 89,110 lines for the second.

**Step 3: scan the full closure.**

```bash
python3 scripts/audit_escapes.py --root ../gln-closure \
  --target-theorem RiemannHypothesis --json ../gln-closure/escapes.json
```

Expected: exit status 0, no forbidden hits, and no top-level declaration of `RiemannHypothesis`.

**Step 4: build and check this repository.**

```bash
bash scripts/verify.sh
```

Use `bash scripts/verify.sh --skip-cache` if the Mathlib cache is already present.

## 9. Verdict

- **Static audit of the 649-file upstream closure:** PASS. No forbidden escape hatches were found, and no local redefinition of `_root_.RiemannHypothesis` exists.
- **Local kernel build:** PASS. Compiled `MinimalRH`, `Verify`, and `Examples.SmokeCheck` cleanly with Lean `v4.34.1` on a 14-core / 19 GiB RAM VM; all 4 `#print axioms` reports use only `{propext, Classical.choice, Quot.sound}`.
- **Independent multi-kernel verification of this extraction:** PASS. Whole-environment `leanchecker --fresh` passed on `MinimalRH`, `Verify`, and `Examples.SmokeCheck`, and independent Rust `nanoda 0.4.33` passed on `MinimalRH` (112,923 decls), `Verify` (121,463 decls), `Examples.SmokeCheck` (112,924 decls), `PlanarCrossingOnly` (33,385 decls), and 22 named downstream theorems in `Examples` (124,122 decls), all with exit 0 and only `{propext, Classical.choice, Quot.sound}`. Forged negative controls were rejected (`AddFalse` by `leanchecker`, `lean4checker`, and `nanoda`; `ReplaceAxiom` by `leanchecker` and `lean4checker`; `nanoda` was run on `AddFalse` only). See [MULTI_KERNEL_REPORT.md](MULTI_KERNEL_REPORT.md).
- **Independent upstream verification:** reported in section 7.
