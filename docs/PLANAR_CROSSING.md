# Stage 1: Planar Wire Crossings

A standalone guide to `GaussianModel.Foundations.PlanarCrossing`: **78 files, 12,551 lines, no number-theory dependencies**. It is the first stage of the Riemann Hypothesis proof sliced from [`constantterm/gln`](https://github.com/constantterm/gln) (commit `9924a353b78b2920c20fdf585ae0e302d6206451`, Apache License 2.0, toolchain `leanprover/lean4:v4.34.1`, Mathlib rev `d13f23b723b8a846827a245b89c10fc7d3f11612`).

This guide is based on a reading and static audit of the source. The Lean definitions are authoritative: for exact quantifiers, tolerances and parameter ranges, read `PlanarCrossing/Defs.lean`.

## 1. The statement in plain terms

Take two bundles of wires, each carrying `k` bits, and make them cross. Can that crossing be rebuilt, even approximately, from a modest number of networks that have almost no capacity to carry information across each other?

The theorem says no, in the precise sense defined by the Lean files. A real crossing has a cost that thin, nearly planar pieces cannot supply for free.

## 2. The formal statement

The crossing is a 4-corner tensor. For `k`-bit values at the corners:

```
crossing (2^k) (x_0, x_1, x_2, x_3) = 1   iff   x_0 = x_2  and  x_1 = x_3
                                      0   otherwise
```

One wire bundle joins corner 0 to corner 2, and the other joins corner 1 to corner 3.

| Name | Role |
| --- | --- |
| `crossing` | The target tensor: two crossing `k`-bit wires |
| `IsThin δ k F` | `F` is a 4-corner tensor network with tiny diagonal crossing capacity, at most `2^{δk}` |
| `nearSpan` | The notion of approximation by a span of networks |
| `CrossingBuilt` | The hypothesis that `crossing (2^k)` can be approximated by at most `2^{δk}` thin networks |
| `Seed.Claim` | `¬ CrossingBuilt` |
| `Seed.claim` | The proof: `Seed.claim : Claim` |

Note the direction: `CrossingBuilt` is the statement being **refuted**. The theorem is `Seed.claim`.

## 3. How the proof works

The argument is a diagonalization, in the family of self-reference arguments familiar from computability theory.

### 3.1 Compression

Assume `CrossingBuilt`. The assumed cheap implementation of crossings is then used to compress large counted planar tile-sets (universal machines, `UniversalSystem`) into strictly smaller ones. The result is `exists_small_agreeing_with_system`: a small counted tile-set that agrees with `S.value h x + 1/2`.

The supporting machinery includes:

| Component | Files or topic |
| --- | --- |
| Uncrossing moves | `PlanarCrossing/Trees/Moves.lean` |
| Surface partitioning through Euler's formula | `PlanarCrossing/Division/Euler.lean`, `PlanarCrossing/Division/Pieces.lean` |
| Combinatorial tools | `SortingNetworks`, `Packing`, `RibbonCutting` |

### 3.2 The self-referential contradiction

`PlanarCrossing/Compression/Diagonal.lean` closes the argument in `claim_of`, which assumes `hX : CrossingBuilt`:

1. Compress a universal system `U` with `half = true` (the `+ 1/2` offset) into `P₁`.
2. Narrow to `S`.
3. Compress with `half = false` (the `+ 0` offset) into `P₂`.
4. Feed `P₂` to `U`, obtaining an input `x` at which `P₂.value = U.value`.

This self-application yields integers `z` and `z'` with

```
|z + z' + 1/2| ≤ 2/5
```

The inequality unfolds to `-9/10 ≤ z + z' ≤ -1/10`, so

```
z + z' < 0 < z + z' + 1
```

The integer `z + z'` would have to lie strictly between `-1` and `0`. No such integer exists, and `omega` finishes the proof.

The half-integer offset does the work of "flip the answer" in a classical diagonal argument. The slack between `2/5` and `1/2` leaves room for approximation error while keeping the two cases apart.

## 4. How the result feeds Stage 2

Stage 1 is qualitative: crossings cannot be had from thin pieces. Stage 2 turns that into a number that can be used analytically.

1. **Surcharge.** `Seed.claim` shows that the crossing wires `bitWire 0 2 * bitWire 1 3` cannot be built from thin pieces without a fixed surcharge `1 + γ` (`not_affords`).
2. **`CostComplexityMeasures`.** The surcharge forces the complexity measure (`IsComplexityMeasure`) to be strictly nontrivial.
3. **`Cube`.** Log-determinant-like `Volumes`, taken over an ultrafilter (`Filter.hyperfilter ℕ`), give a strictly positive constant `D > 0` with an exact linear Pythagorean identity (`euclid: ∫ vol(mergeRow Z) = D · |Z|`), and a continuous-rank linear space (`Ranked`, `Complete`).
4. **`ChargedBits`.** `Cube.initialChargedBitModelsExist_of_seedClaim Seed.claim` glues finite fibres into a `World` carrying an infinite family of reversible bit gates and orthonormal `Flag` variables.

The positivity `D > 0` is where the combinatorial lower bound enters the rest of the proof. Stages 3 to 6 build on that continuous-rank universe.

## 5. Why Stage 1 may be interesting on its own

Keep two categories separate.

### 5.1 What is formally proven

- The refutation of `CrossingBuilt`, exactly as defined in the 78 Lean files.
- The compression and combinatorial lemmas used to reach it, with their stated hypotheses.
- A static scan of the full 649-file closure (which includes these files) found no `sorry`, `admit`, `axiom` declarations or `native_decide`.

The upstream repository was reported as independently kernel-checked by MIT mathematician Andrew V. Sutherland, using six independent checkers and only the axioms `propext`, `Classical.choice` and `Quot.sound`.

### 5.2 Potential applications (none proven here)

| Area | Possible connection | What would still have to be shown |
| --- | --- | --- |
| Tensor-network simulation of quantum circuits | Limits on removing wire crossings (swaps) by low-capacity planar networks | A translation from circuit contraction models to `IsThin` and `nearSpan`. A crossing is a swap operation, which is easy to simulate by itself, so this theorem alone does **not** imply that any circuit family is hard to simulate. |
| Communication complexity | A crossing forces two independent messages through shared structure | A reduction from a communication model to these networks, with explicit error and size parameters. |
| VLSI and chip routing | A cost for crossings that cannot be designed away | A model of wires, layers and area that matches the tensor formalism. Physical chips use multiple metal layers, so planarity is not a given. |

Three cautions apply to all of these:

- **Constants.** A diagonal argument typically shows that something is impossible without giving useful numerical bounds. Do not assume practical values of `δ` or `γ` without extracting them from the Lean statements.
- **Model specificity.** "Thin" and "approximate" have precise meanings here. A result about a different notion of either needs its own proof.
- **Novelty.** Whether this lower bound is new relative to the tensor-network and circuit-complexity literature has not been checked.

## 6. Suggested reading order

1. `PlanarCrossing/Defs.lean`: the objects and `Seed.Claim`.
2. `PlanarCrossing/Compression/Diagonal.lean`: the contradiction, which shows what the rest must deliver.
3. `PlanarCrossing/Main.lean`: how the pieces are assembled.
4. `PlanarCrossing/Trees/Moves.lean` and `PlanarCrossing/Division/`: the combinatorial engine.

A good first research check: write out `CrossingBuilt` in ordinary mathematical notation with every quantifier explicit, then test whether your target model (circuit, protocol or layout) really is an instance of it.
