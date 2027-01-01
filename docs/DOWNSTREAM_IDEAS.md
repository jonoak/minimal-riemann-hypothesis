# Downstream Ideas: What to Build on This Core

A roadmap for researchers and Lean developers working with the two extracted entry points:

| Entry | Module | Files | Lines |
| --- | --- | --- | --- |
| Minimal RH | `GaussianModel.Foundations.Assembly.RiemannHypothesis` | 586 | 82,180 |
| Full Foundations | `GaussianModel.Foundations.RiemannHypothesisAndCodes` | 649 | 89,110 |

Everything below is **proposed work**. None of it is delivered by this repository unless a Lean file says so. Literature results are quoted as targets and should be checked against the original papers before formalizing.

## 1. Making GRH-conditional results unconditional in Lean 4

The source analysis reports that the Foundations development proves Mathlib's `_root_.RiemannHypothesis` and GRH for Hecke L-functions. Classical theorems that assume GRH then become natural targets. The work lies in the bridges: matching statements, and formalizing the conditional argument itself.

**Shared first step (do this before anything else):** locate the exact Lean statement of GRH for Hecke characters (`Statement.RiemannHypothesis`, `RiemannHypothesisForCharacter`), record which of the two closures contains its general proof, and state the Dirichlet L-function consequence in Mathlib vocabulary.

- **Gate:** a `sorry`-free theorem covering every Dirichlet character, including imprimitive ones, whose `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`.
- **If it fails:** the three projects below stay conditional until the bridge exists.

The trivial character over `ℚ` already has a bridge to `riemannZeta` (through `HeckeCharacters₂.zeta`). It is a useful template.

### 1a. Deterministic polynomial-time Miller primality testing

The exact gap from Hecke or Dirichlet GRH to a verified deterministic test:

| Step | Content | Status |
| --- | --- | --- |
| 1 | Hecke GRH over `ℚ` implies GRH for Mathlib's Dirichlet L-functions | Bridge to be written |
| 2 | Explicit formula or smoothed character-sum estimate with explicit dependence on the conductor | To be formalized |
| 3 | Ankeny/Bach bound: under GRH, a proper subgroup of `(ℤ/nℤ)ˣ` misses some integer of size `O(log² n)` (Bach's explicit form: `2 log² n`) | To be formalized |
| 4 | Miller witness theorem: for odd composite `n`, some base below that bound is a witness | To be formalized |
| 5 | Polynomial running time in the bit length of `n` | Needs a chosen cost model |

The least quadratic non-residue bound is the special case that shows the technique. Miller's test needs the subgroup version, including composite moduli.

- **First cheap check:** prove steps 4 and 5 with step 3 as an explicit hypothesis. This isolates the analytic work.
- **Gate:** step 3 with any explicit constant `C` in `C log² n` is enough for polynomial time. Sharpening to Bach's constant can come later.

### 1b. Artin's Primitive Root Conjecture (Hooley, 1967)

Hooley's theorem assumes GRH for the Dedekind zeta functions of the Kummer extensions `ℚ(ζ_q, a^{1/q})`, for squarefree `q`. It yields a density for the primes `p` with `a` as a primitive root, positive when `a` is not `-1` and not a perfect square.

Work needed:

1. Identify the Dedekind zeta function of a number field `K` with the trivial Hecke character over `K`.
2. An effective prime ideal or Chebotarev estimate with error uniform in the degree and discriminant. This is the main obstacle: a bound with an unspecified constant depending on the field is **not** enough.
3. Discriminant bounds for Kummer extensions.
4. Hooley's sieve and the density computation.

- **First cheap check:** inspect the constant `C` in the Weil bound `WeilBound K` (Stage 5) and in its consequences, and determine how it depends on `K`.
- **Gate:** if uniformity in `K` cannot be derived, route through GRH plus a separately formalized explicit formula, instead of using the Weil bound directly.

### 1c. Explicit prime-counting error bounds

Target in stages:

1. `|π(x) - li(x)| = O(√x · log x)`.
2. A version with an explicit constant and starting point.
3. Schoenfeld's form: `|π(x) - li(x)| < √x · log x / (8π)` for `x ≥ 2657`.

Stage 1 is the cheapest of the three projects in this section and a good entry point, since RH over `ℚ` needs no extra number field bridge. Stage 3 also needs careful constants and verified computation for small `x`, which should be done without `native_decide` to keep the axiom profile clean.

- **Gate:** stage 1 stated against Mathlib's prime-counting function, with `li` defined transparently.

## 2. Slicing other engines out of `constantterm/gln`

`scripts/extract_closure.py` can be pointed at other entry modules. The full repository has 129,497 Lean files and 18,202,147 lines, so measure each closure before committing to it.

| Candidate | Reported goal | Known size information | Caveat |
| --- | --- | --- | --- |
| `GaussianModel.ArthurParameters` | Arthur-Ramanujan bounds for split reductive groups | 103K lines in the directory; a 2,679-file closure, all inside `GaussianModel` | Definitions such as `InSpectrum` and `HasArthurForm` need review |
| `PCurvature` | Grothendieck-Katz conjecture | 71K lines in the directory | Depends on the purity layer, so the closure is larger than the directory |
| `AnabelianGeometry` | Section Conjecture | 4.2M lines in the directory | Strictly downstream of heavy machinery; a poor candidate for a small slice |

A claim in this table is what the source analysis reports, not an audit result for that slice. The escape-hatch scan described in this repository covered the 649-file closure only.

- **First cheap check:** for `ArthurParameters`, test whether the trivial representation satisfies `InSpectrum`. A surprising answer points to a definition that does not mean what its name suggests.
- **Gate per slice:** it builds on its own, passes the escape scan, shows only the three standard axioms, and its headline statement has been read by someone in the field.

## 3. A general audit toolkit for very large formal proofs

`scripts/extract_closure.py` and `scripts/audit_escapes.py` can grow into a CI and research tool for multi-million-line developments.

Suggested features, in order of value:

1. **Axiom report per headline theorem.** Run `#print axioms` in CI and fail on anything outside an allow list. This is stronger evidence than text search.
2. **Escape-hatch scan.** Cover `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `partial`, `skipKernelTC`, `addDeclWithoutChecking`, `run_cmd`, `elab` and custom syntax.
3. **Macro review list.** Report local macros for human reading. The 649-file closure has 9 (`same_coordinates`, `in_class`, `off_sites`, `fresh`, `easy_short`, `easy_hyp`, `easy_fixed`, `easy`).
4. **Statement surface report.** List every project definition reachable from a headline theorem's type, so reviewers know what they must read. Kernel checking cannot tell whether a definition matches the intended mathematics.
5. **Shadowing check.** Flag local redefinitions of Mathlib names used in headline statements.
6. **Non-vacuity checklist.** Require witnesses that key hypotheses and structures are inhabited.
7. **Closure diffs.** On each upstream update, report files that entered or left the closure.

- **Gate:** seed a test tree with one deliberate instance of each escape hatch. The tool must catch all of them, with comments and strings handled correctly.

## 4. Simplifying and explaining the proof

The difference between the two entries is 63 files and 6,930 lines. The 586-file core is where simplification work should start. These are **hypotheses to test**, not known redundancies.

| Idea | Question to answer | First cheap check |
| --- | --- | --- |
| Decouple from ultralimits | Can the ultrafilter volumes (Stage 2) or the rescaled `ModelUltralimit` (Stage 3) be replaced by finite statements with explicit error terms? | List every declaration that uses `Filter.hyperfilter` or `ModelUltralimit`, and which limit properties each one needs |
| Specialize to `ℚ` | How much general number field machinery does the `ℚ` statement really require? | Trace the import paths from the minimal entry to `ArtinReciprocity` and `Hecke` modules |
| Trim unused declarations | How much of the file closure is unused at declaration level? | Compute the constant dependency graph of the final theorem and compare it with the file closure |
| Modularize Stage 1 | Can `PlanarCrossing` be a standalone library? | Build it with only its own files and Mathlib |
| Human-readable account | Can each stage be stated as a few theorems in ordinary notation? | Write the interface theorem between each pair of stages and check it against the Lean types |

The six stages, for reference:

1. `PlanarCrossing`: diagonalization on wire crossings.
2. `CostComplexityMeasures`, `Cube`, `ChargedBits`, `Flag`: crossing cost to continuous rank.
3. `Theta`, `Sheaves`, `Places`, `Ultralimits`: number fields and the approximate Frobenius (`Code`).
4. `CodesAndCurves`, `RiemannRoch`, `Slopes`, `MovingDivisors`, `Fibres`: the synthetic `Curve`.
5. `Graphs`, `Orbits`: intersection positivity and the Weil bound.
6. `Hecke`, `ArtinReciprocity`, `Assembly`: Landau positivity and the final statement.

A declaration-level trim is the most mechanical of these and the safest place to begin: every change is checked by rebuilding, then confirming that the headline statement and its axiom list are unchanged.

## 5. Suggested order

| Order | Project | Why |
| --- | --- | --- |
| 1 | Dirichlet GRH bridge (section 1) | Small, and unlocks the arithmetic applications |
| 2 | Audit toolkit items 1 and 2 (section 3) | Protects all later work |
| 3 | `O(√x · log x)` prime-counting bound (1c) | First visible application |
| 4 | Miller test with the analytic bound as a hypothesis (1a) | Can proceed in parallel with the analysis |
| 5 | Declaration-level trim (section 4) | Makes the core easier to read |
| 6 | Artin primitive roots (1b) and larger slices (section 2) | Highest effort and most open questions |
