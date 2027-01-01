# Verified `constantterm/gln` Conjecture Slices

Date: 2026-12-31
Upstream: `https://github.com/constantterm/gln` commit `9924a353b78b2920c20fdf585ae0e302d6206451` (Apache License 2.0)
Toolchain: `leanprover/lean4:v4.34.1`, pinned `mathlib4` rev `d13f23b723b8a846827a245b89c10fc7d3f11612`
Build host: AMD Instinct MI300X cloud host (`20` CPU threads, `235 GiB` RAM, CPU-only Lean builds; load average up to ~83 during concurrent builds, so wall times are conservative upper bounds).

## Summary of all compiled & audited slices

Every closure below was extracted with `scripts/extract_closure.py`, scanned with `scripts/audit_escapes.py` (**0 `sorry`/`axiom` across every slice**; **0 forbidden hits** on 6 of 7 slices, with 9 benign `ForMathlib` `elab` macros in DeRham), compiled from source with `lake build`, and checked with `#print axioms` (**only `[propext, Classical.choice, Quot.sound]`**).

| Conjecture / Slice | Entry Module(s) | Files | Lines | DAG Height | Wall Time | Peak Single-Process RSS | Escape Scan | Rust `nanoda 0.4.33` |
|---|---|---:|---:|---:|---:|---:|---|---|
| **Riemann Hypothesis (MinimalRH)** | `GaussianModel.Foundations.Assembly.RiemannHypothesis` | 586 | 82,180 | 32 | 35m 34s (14-core VM) | 6.62 GiB | 0 hits | PASS (112,923 decls, 1m 22s) + `leanchecker --fresh` |
| **Hironaka Resolution of Singularities** | `AlgebraicGeometry.Resolution.MainTheorem` | 498 | 150,140 | 35 | 9m 24s | 7.03 GiB | 0 hits | PASS (70,709 decls, 13.23s, 1.29 GiB) |
| **ABC Conjecture (Effective + Textbook Bridge)** | `AbcConjecture` (`abcQEff`, `uniformEff` + `abc_textbook`) | 2,535 | 316,734 | 201 | 56m 09s | 7.7 GiB | 0 hits | PASS (142,931 decls, 34.85s, 2.49 GiB) |
| **ABC Conjecture (Relative Number Fields)** | `AbcNumberFields.Relative.abcRelative` | 4,144 | 523,980 | 217 | +8m 50s incr. | 8.3 GiB | 0 hits | `lake build` + `#print axioms` (standard 3) |
| **Arthur-Ramanujan (Split Reductive Groups)** | `GaussianModel.ArthurParameters` / `Results.Beyond` | 2,753 | 361,455 | 62 | 1h 04m 09s | 14.6 GiB | 0 hits | PASS (206,557 decls, 3m 07s, 19.8 GiB) |
| **Grothendieck-Katz p-Curvature** | `PCurvature.Main`, `GrothendieckKatz.Final`, `Independence.Varieties` | 4,141 | 506,232 | 136 | 1h 05m 08s | 9.10 GiB | 0 hits | PASS (220,841 decls, 1m 07s, 4.26 GiB) |
| **Fontaine-Mazur / p-adic Hodge DeRham** | `GlobalDeRham.arithmeticRepresentationsAreDeRham`, `DeRhamLocal.loc`, `localIdentity` | 1,789 | 282,930 | 109 | 29m 17s | - | 0 sorry/axiom (9 benign `ForMathlib` elabs) | PASS (154,978 decls, 45s) |
| **Mumford-Tate & Rational Tate (Unconditional)** | `G3Slice.mumfordTate`, `mumfordTateTensor`, `tateRational` | 1,521 | 221,661 | - | 18m 07s | - | 0 hits | PASS (158,172 decls, 49s) |

Bonus whole-directory closure measurements (stats only, not compiled):
- `Sato-Tate` (elliptic curves): 1,613 files, 248,837 lines (`Results.AllFields`: 72,639 files, 11.97M lines)
- `ZilberPink`: 6,261 files, 894,325 lines (DAG height 229)
- `Selberg lambda = 1/4` (`Results.Fronts.EigenvalueOneQuarter`): 7,973 files, 949,129 lines

## Verbatim `#print axioms` transcripts

### 1. Resolution of Singularities (498 files, Mathlib only)
```text
'Hironaka.strongResolutionOfSingularitiesCharZeroRelDim_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Hironaka.weakResolutionOfSingularitiesCharZero_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 2. ABC Conjecture (2,535 files + 1,609 relative) & 16 Downstream Consequences
Upstream `gln` defines textbook `AbcFoundations.AbcConjecture` and proves the effective version `AbcNumberFields.abcQEff`. Our short kernel-checked bridge `abc_textbook` closes the link directly from `abcQEff` to `AbcFoundations.AbcConjecture`.
```text
'abc_textbook' depends on axioms: [propext, Classical.choice, Quot.sound]
'AbcNumberFields.abcQEff' depends on axioms: [propext, Classical.choice, Quot.sound]
'AbcNumberFields.uniformEff' depends on axioms: [propext, Classical.choice, Quot.sound]
'AbcNumberFields.natAt_K0' depends on axioms: [propext, Classical.choice, Quot.sound]
'AbcNumberFields.Relative.abcRelative' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Built on top of `abc_textbook` in [`minimal-abc-conjecture/Examples/`](https://github.com/jonoak/minimal-abc-conjecture) (7 files, 0 escape hatches, **all 16 unconditional theorems checked by Rust `nanoda 0.4.33`**):
- Diophantine & prime consequences (9 theorems; `nanoda`: 143,134 declarations in 34.94s, 2.47 GiB RAM, exit 0):
  - `unconditional_asymptotic_flt`, `unconditional_fermat_catalan`, `unconditional_beal_finiteness` (`Examples/FermatCatalan.lean`)
  - `unconditional_infinitely_many_non_wieferich_primes`, `unconditional_infinitely_many_non_wieferich_base2` (`Examples/NonWieferichPrimes.lean`)
  - `unconditional_pillai_finite`, `unconditional_hall_conjecture` (`Examples/PillaiAndHall.lean`)
  - `unconditional_consecutive_powerful_triples_finite`, `unconditional_radical_consecutive_lower_bound` (`Examples/ConsecutivePowerful.lean`)
- Elliptic curve & radical consequences (7 theorems; `nanoda`: 143,158 declarations in 58.62s, 2.31 GiB RAM, exit 0):
  - `unconditional_szpiro`, `unconditional_szpiro_semistable`, `unconditional_szpiro_coprime` (`Examples/SzpiroAndGranville.lean`)
  - `unconditional_radical_cubic_lower_bound`, `unconditional_powerful_cubic_values_finite`, `unconditional_perfect_power_cubic_values_finite`, `unconditional_mordell_finite` (`Examples/SzpiroAndGranville.lean`)

### 5. Fontaine-Mazur / p-adic Hodge DeRham (1,789 files) & Mumford-Tate / Rational Tate (1,521 files)
- **DeRham (`GlobalDeRham.arithmeticRepresentationsAreDeRham`, `DeRhamLocal.loc`, `localIdentity`):** Built in 29m 17s, Rust `nanoda` verified **154,978 declarations in 45s**, exit 0, standard 3 axioms.
- **Mumford-Tate & Rational Tate (`G3Slice.mumfordTate`, `mumfordTateTensor`, `tateRational`):** Wired unconditionally from `HeightLimitLattices.coreGen` and `.core`, built in 18m 07s, 0 forbidden escape hits, Rust `nanoda` verified **158,172 declarations in 49s**, exit 0, standard 3 axioms.

### 6. Additional RH Downstream Proofs (`Examples/ArtinKummerGRH.lean`, Rust `nanoda`: 122,272 decls in 43.73s)
- `cyclotomic_dedekind_zeta_grh`, `kummer_numberField`, `kummer_exists_root`, `kummer_dedekind_zeta_grh` (Dedekind zeta GRH for Hooley's Kummer splitting fields `(X^n - a).SplittingField`), `quadratic_dedekind_zeta_grh`, `quadratic_residue_prime_race`, and `infinite_setOf_prime_and_eq` (Dirichlet's theorem on infinitely many primes in every coprime progression via `primes_in_ap_sqrt_error_main` + Chebyshev).

### 3. Arthur-Ramanujan for Split Reductive Groups (2,753 files)
```text
'ArthurParameters.ramanujan_conjecture_arthur_form' depends on axioms: [propext, Classical.choice, Quot.sound]
'ArthurParameters.generic_tempered_of_iwahori_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ArthurParameters.Chevalley.inSpectrum_of_tempered' depends on axioms: [propext, Classical.choice, Quot.sound]
'Results.arthurForm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Results.genericTempered' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 4. Grothendieck-Katz p-Curvature Conjecture (4,141 files)
```text
'PCurvatureTheory.grothendieck' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrothendieckKatz.grothendieck' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrothendieckKatz.katz' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrothendieckKatz.independenceOnVarieties' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrothendieckKatz.independenceOverFunctionFields' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrothendieckKatz.lieAlgebraIsSubspace' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Non-vacuity sanity check compiled alongside the slice:
```text
'exp_not_zeroCurvature' depends on axioms: [propext, Classical.choice, Quot.sound]
'zero_zeroCurvature' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Honest scope notes and caveats

- **Independent second-kernel replay:** All seven headline slices (Riemann Hypothesis, Resolution of Singularities, ABC Conjecture, Arthur-Ramanujan, Grothendieck-Katz p-curvature, Fontaine-Mazur / p-adic Hodge DeRham, and Mumford-Tate / Rational Tate) passed independent Rust `nanoda 0.4.33` verification (`unpermitted_axiom_hard_error = true`, permitting only `propext`, `Classical.choice`, `Quot.sound`) on their exported theorem dependency closures (70,709 to 220,841 declarations each, exit 0). Whole-environment `leanchecker --fresh` replay has been run on `MinimalRH`, `Verify`, and `Examples.SmokeCheck` (see [MULTI_KERNEL_REPORT.md](MULTI_KERNEL_REPORT.md)), not yet on the six additional slices.
- **Resolution of singularities:** Functoriality is proved for smooth morphisms of constant relative dimension and field extensions (not arbitrary smooth morphisms); blow-up centers are not stated to be smooth; properness is stated (projectivity is not).
- **ABC Conjecture:** Upstream `Challenge.lean` does not include an ABC statement; our bridge `abc_textbook` connects `abcQEff` to `AbcFoundations.AbcConjecture` and should have its statement definitions reviewed by an arithmetic geometer.
- **Arthur-Ramanujan:** Non-vacuity is confirmed (`inSpectrum_of_tempered` proves every unitary tempered parameter lies in spectrum). Scope covers spherical places and split groups over number fields defined as groups generated by root subgroups; a witness for the hypotheses of `genericTempered` was not separately constructed.
- **Grothendieck-Katz p-curvature:** Non-vacuity of the zero-curvature predicate was checked (`exp_not_zeroCurvature`, `zero_zeroCurvature`), and the Lean kernel accepts all theorems with standard axioms, but human mathematical review of the statement definitions is recommended before announcing it.
