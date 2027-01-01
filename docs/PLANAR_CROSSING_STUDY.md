# Planar Wire Crossings: a standalone study of Stage 1

`GaussianModel.Foundations.PlanarCrossing` is a self-contained Lean 4 development (Lean 4.34.1) of one combinatorial statement: two crossing `k`-bit wires cannot be approximately assembled from a small number of square networks that carry almost nothing diagonally.

| | |
| --- | --- |
| Size | 78 files, 12,551 lines, import DAG height 9 |
| Imports | Its own files and `Mathlib` (imported whole). No project number-theory module. |
| Theorem | `GaussianFoundations.Seed.claim : GaussianFoundations.Seed.Claim` |
| Entry point | `PlanarCrossingOnly.lean` (`planar_crossing_impossible`) |
| Unfolded form and sanity checks | `Examples/PlanarCrossingCheck.lean` |
| Axioms | `propext`, `Classical.choice`, `Quot.sound` |

Sections 1 to 5 describe the Lean source. Section 6 separates what is proven from what is open. Statements marked "not checked in Lean" are hand arguments or background knowledge.

## 1. Inventory

"Zero number theory" means that no file imports a number-theoretic module of this project. Because the files import all of `Mathlib`, it is not a claim about which Mathlib modules are loaded.

| Sub-module | Files | Lines | Role |
| --- | ---: | ---: | --- |
| `(top level)` | 7 | 978 | Definitions, shared statements, approximation lemmas, assembly |
| `Trees` | 7 | 1,072 | Uses the hypothesis to rewrite patch counts as sums over plane-tree networks |
| `PlanarityCertificate` | 6 | 1,163 | Locally checkable certificate that a network is a disc |
| `Division` | 7 | 1,183 | Cuts a network on a low-genus surface into bounded pieces |
| `Cut` | 6 | 909 | Recasts a counted tile set as tilings by bounded patches |
| `Drawing` | 8 | 1,215 | Draws plane networks with tiles of degree at most 3; edge contraction |
| `Compression` | 5 | 740 | One compression round, its iteration, and the diagonal contradiction |
| `Circuit` | 8 | 1,393 | Simulates a guessing machine by a counted tile set, with circuit-size bounds |
| `SortingNetworks` | 3 | 546 | Replaces multiset send/receive checks by neighbour routing (bitonic sort) |
| `Packing` | 7 | 980 | Turns a counting system into a send/receive machine |
| `Surface` | 3 | 552 | Rewrites a tile set value as a sum over surfaces with few handles |
| `RibbonCutting` | 6 | 1,178 | Narrows a tile set into a system with a smaller size bound |
| `UniversalSystem` | 5 | 642 | A system that simulates any small enough counted tile set |
| **Total** | **78** | **12,551** | |

Line count per file:

- `(top level)`: `ApproximateSpans` 237, `CompressionStatements` 111, `Defs` 41, `Machines` 169, `Main` 22, `PlaneGraphs` 154, `PlaneNetworks` 244
- `Trees`: `CrossingHypothesis` 142, `Main` 172, `Moves` 169, `NetworksOnWirings` 145, `PatchesWiringsGrids` 155, `PlanarNetworks` 173, `PlaneTreesDigits` 116
- `PlanarityCertificate`: `Basic` 149, `Main` 93, `Nested` 290, `SimpleGraphs` 226, `Soundness` 215, `SpanningTreeTour` 190
- `Division`: `Defs` 81, `EdgeIncidenceWire` 80, `Euler` 226, `Main` 213, `Pieces` 186, `Ranks` 183, `Stage` 214
- `Cut`: `Count` 265, `Main` 122, `Relabelling` 181, `Shapes` 118, `Tilings` 111, `UncountedShapes` 112
- `Drawing`: `Arrays` 155, `Basic` 170, `Contraction` 204, `DrawnNetworksGadget` 106, `Main` 162, `Sums` 166, `TagSubstitution` 146, `VertexSplitting` 106
- `Compression`: `Diagonal` 91, `Digits` 171, `FrameSums` 122, `InductionStep` 285, `Main` 71
- `Circuit`: `Arithmetic` 185, `Frame` 120, `Grid` 93, `Logic` 211, `Main` 139, `Part01` 219, `PlaneNetworks` 149, `PropertyCircuits` 277
- `SortingNetworks`: `BatcherBitonic` 227, `Main` 99, `RoutingMachine` 220
- `Packing`: `Bounds` 101, `Line` 189, `Main` 121, `RoutingMachine` 127, `State` 184, `Value` 115, `Words` 143
- `Surface`: `FillingIncidence` 225, `Fillings` 166, `Main` 161
- `RibbonCutting`: `Codes` 112, `Glue` 264, `Main` 180, `PolynomialCircuit` 185, `System` 201, `Words` 236
- `UniversalSystem`: `Description` 209, `LookupChain` 96, `Main` 98, `Runs` 120, `System` 119

## 2. Definitions, verbatim from `Defs.lean`

All are in the namespace `GaussianFoundations.Seed`, with `variable {ι : Type*}`; `ofInt K Z` is the entrywise cast of an integer tensor `Z` into `K`.

```lean
def crossing (N : ℕ) (x : Fin 4 → Fin N) : ℤ := if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0

def IsSquare {N : ℕ} (ab bc cd da ac bd : ℕ) (F : (Fin 4 → Fin N) → ℤ) : Prop :=
  ∃ (A : Fin N → Fin da → Fin ab → Fin ac → Bool) (B : Fin N → Fin ab → Fin bc → Fin bd → Bool)
    (C : Fin N → Fin bc → Fin cd → Fin ac → Bool) (D : Fin N → Fin cd → Fin da → Fin bd → Bool),
    ∀ x, F x = ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
      if A (x 0) l i p ∧ B (x 1) i j q ∧ C (x 2) j k p ∧ D (x 3) k l q then 1 else 0

def IsThin (δ : ℝ) (k : ℕ) (F : (Fin 4 → Fin (2 ^ k)) → ℤ) : Prop :=
  ∃ (θ : ℝ) (ab bc cd da ac bd : ℕ), 0 ≤ θ ∧ θ ≤ 1 ∧ IsSquare ab bc cd da ac bd F ∧
    (ab : ℝ) ≤ 2 ^ ((θ + δ) * k) ∧ (cd : ℝ) ≤ 2 ^ ((θ + δ) * k) ∧
    (bc : ℝ) ≤ 2 ^ ((1 - θ + δ) * k) ∧ (da : ℝ) ≤ 2 ^ ((1 - θ + δ) * k) ∧
    (ac : ℝ) ≤ 2 ^ (δ * k) ∧ (bd : ℝ) ≤ 2 ^ (δ * k)

def Near (ε : ℝ) (𝓕 : Finset (ι → ℤ)) (v : ι → ℝ) : Prop :=
  ∃ u ∈ Submodule.span ℝ (ofInt ℝ '' (𝓕 : Set (ι → ℤ))), ∀ i, |v i - u i| ≤ ε

def nearSpan (K : Type*) [Field K] (ε : ℝ) (𝓕 : Finset (ι → ℤ)) : Submodule K (ι → K) :=
  Submodule.span K (ofInt K '' {Z | Near ε 𝓕 (ofInt ℝ Z)})

def CrossingBuilt : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ C : ℝ, ∀ᶠ k : ℕ in Filter.atTop, ∃ 𝓕 : Finset ((Fin 4 → Fin (2 ^ k)) → ℤ),
    (𝓕.card : ℝ) ≤ 2 ^ (δ * k) ∧ (∀ F ∈ 𝓕, IsThin δ k F) ∧
    ofInt ℚ (crossing (2 ^ k)) ∈ nearSpan ℚ (2 ^ (-(C * k))) 𝓕

def Claim : Prop := ¬ CrossingBuilt
```

Note the direction: `CrossingBuilt` is the hypothesis being refuted.

## 3. Tensor-network translation

### 3.1 The crossing

`crossing N (x0, x1, x2, x3) = [x0 = x2] [x1 = x3]`. It is a 4-leg tensor in which one identity wire joins corner 0 to corner 2 and another joins corner 1 to corner 3.

### 3.2 `IsSquare`: four cores on a square

Four Boolean cores sit at the corners, each with one open leg of dimension `N` and three internal legs. `F x` is the full contraction over six internal indices.

| Core | Open leg | Internal legs |
| --- | --- | --- |
| `A` | `x0` | `l` (`da`), `i` (`ab`), `p` (`ac`) |
| `B` | `x1` | `i` (`ab`), `j` (`bc`), `q` (`bd`) |
| `C` | `x2` | `j` (`bc`), `k` (`cd`), `p` (`ac`) |
| `D` | `x3` | `k` (`cd`), `l` (`da`), `q` (`bd`) |

```
   x0  A ----- ab ----- B  x1
       | \             / |
       |   ac       bd   |
      da      \   /      bc        (ac joins A to C, bd joins B to D;
       |        X        |          the two diagonals cross)
       |      /   \      |
   x3  D ----- cd ----- C  x2
```

So `ab, bc, cd, da` are perimeter bond dimensions and `ac, bd` are the diagonal (crossing) bond dimensions.

The cores take values in `Bool`. Each entry of `F` is therefore a nonnegative integer that counts consistent internal labelings. This is narrower than a tensor network with arbitrary real or complex cores. Signs and complex weights enter only through the linear combinations in `nearSpan`.

### 3.3 `IsThin`: the capacity budget

For `N = 2^k` there must be a `θ` in `[0, 1]` with:

| Bonds | Cap |
| --- | --- |
| `ab`, `cd` | `2^{(θ+δ)k}` |
| `bc`, `da` | `2^{(1-θ+δ)k}` |
| `ac`, `bd` | `2^{δk}` each |

The perimeter has about `k` bits of capacity per pair of adjacent sides, split between the two directions by `θ`. The diagonals have only `δk` bits. Different members of a family may use different `θ`.

### 3.4 Approximation

`Near ε 𝓕 v` says that `v` is within `ε`, entry by entry, of the **real** span of `𝓕`. `nearSpan K ε 𝓕` is the `K`-span of all **integer** tensors that are near in that sense. `CrossingBuilt` asks that for every `δ > 0` and every real `C`, for all large `k`, some family of at most `2^{δk}` thin networks has the crossing in `nearSpan ℚ (2^{-Ck}) 𝓕`.

Two consequences:

- The coefficients inside `Near` are unrestricted reals. Integer tensors are then combined again over `ℚ`. This is not the same as approximating the crossing in operator or Frobenius norm by one network.
- The field does not matter in characteristic zero: `ofInt_mem_nearSpan` (in `ApproximateSpans.lean`) moves membership between `K` and `ℚ`. `crossing_not_built_complex` uses it to state the theorem over `ℂ`.

### 3.5 The theorem with its quantifiers

From `Examples/PlanarCrossingCheck.lean`:

```lean
theorem crossing_not_built :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ k₀ : ℕ, ∃ k ≥ k₀,
      ∀ 𝓕 : Finset ((Fin 4 → Fin (2 ^ k)) → ℤ),
        (𝓕.card : ℝ) ≤ 2 ^ (δ * k) → (∀ F ∈ 𝓕, IsThin δ k F) →
          ofInt ℚ (crossing (2 ^ k)) ∉ nearSpan ℚ (2 ^ (-(C * k))) 𝓕
```

- `δ` and `C` are existential. The proof is by contradiction and the statement gives no numerical values.
- The conclusion holds for arbitrarily large `k`, not necessarily for every large `k`.
- `δ < 1` is forced: `crossing_isSquare` shows the crossing is a square with side bonds 1 and diagonal bonds `N`, so `crossing_isThin` makes it thin whenever `δ ≥ 1`. The hypotheses are therefore satisfiable and the statement is not empty.

### 3.6 What a one-cut rank argument gives (not checked in Lean)

Cutting a square between `{A, D}` and `{B, C}` severs `ab, cd, ac, bd`, so the flattening `(x0 x3 | x1 x2)` of a thin square has rank at most `2^{(2θ+4δ)k}`. Cutting between `{A, B}` and `{C, D}` bounds the rank of `(x0 x1 | x2 x3)` by `2^{(2-2θ+4δ)k}`. The crossing has full rank `2^{2k}` in both.

So if every member had `θ ≤ 1/2` (or every member `θ ≥ 1/2`), `δ < 1/5`, and the combination were exact, rank counting would already rule it out. That argument does not cover a family mixing the two orientations, because the two groups are low rank in **different** flattenings, and it does not directly treat the integer rounding in `nearSpan`. This is a plausible reading of where the difficulty lies. Whether a short linear-algebra proof covers the general case has not been investigated here.

## 4. How the proof fits together

`Main.lean` is a single term:

```lean
theorem claim : Claim :=
  Round.claim_of
    (Round.roundClaim treesClaim (Cut.cutClaim labelledPlaneGraphStatement_holds Division.divisionClaim Draw.contract) Draw.draw)
    (Circ.machineClaim Draw.draw) sortClaim packClaim universalClaim (Narrow.narrow surfaceClaim Division.piecesClaim)
```

The dependency is a tree, not a chain:

```
claim_of  (Compression/Diagonal)
├─ compression round (needs CrossingBuilt)
│   ├─ treesClaim                      Trees
│   ├─ cutClaim                        Cut
│   │   ├─ labelledPlaneGraph...       PlanarityCertificate
│   │   ├─ divisionClaim               Division
│   │   └─ contract                    Drawing
│   └─ draw                            Drawing
├─ machineClaim draw                   Circuit
├─ sortClaim                           SortingNetworks
├─ packClaim                           Packing
├─ universalClaim                      UniversalSystem
└─ narrow                              RibbonCutting
    ├─ surfaceClaim                    Surface
    └─ piecesClaim                     Division
```

`CrossingBuilt` enters only through `treesClaim` and `roundClaim`. The other claims are proven without it.

**Where the hypothesis bites.** `uncross` (`Trees/CrossingHypothesis.lean`) applies it with `δ = 1/(14(t+1))` and `C = D+4`. It concludes that every integer multiple of the crossing is a sum of a few multiples of thin tensors, plus a small error, plus a multiple of `q`. `Trees` uses this to rewrite bounded-degree constraint-counting problems (`IsPatch`) as signed dyadic sums of plane-tree networks.

**Compression.** `RoundClaim` takes a counted tile set of size bound `g·V` and returns one of size bound `V` with the same value modulo integers up to `2^{-n}`, at a controlled cost in the other parameters. `compress` (`Compression/Main.lean`) iterates it.

**Simulation chain.** A counting system is packed into a send/receive machine (`Packing`), its communication is routed through a sorting network (`SortingNetworks`), and the resulting machine becomes a counted tile set (`Circuit`). Compression then applies. `Surface` and `RibbonCutting` turn a tile set back into a system with a smaller bound.

**Diagonal.** `UniversalClaim` gives a system `U` that agrees with any small enough tile set on some input. `claim_of` builds a tile set that agrees with the value of a narrowed `U` plus `1/2` and then plus `0`, modulo integers, each within `1/5`. Evaluating at the input supplied by `U` yields integers `z, z'` with `z + z' < 0 < z + z' + 1`, which is impossible.

## 5. Reading order

`Defs` → `Compression/Diagonal` → `CompressionStatements` (the interfaces between sub-modules) → `Main` → `Trees/CrossingHypothesis` → whichever branch of the tree in section 4 is of interest.

## 6. Applications and open questions

### 6.1 Proven in Lean

- `Seed.claim`, that is `¬ CrossingBuilt`, for exactly the objects in section 2.
- The unfolded rational and complex forms, and the two sanity lemmas, in `Examples/PlanarCrossingCheck.lean`.

Nothing below is proven in this repository.

### 6.2 Tensor-network simulation of quantum circuits

A crossing of two `k`-qubit registers is a register SWAP. SWAP is trivial to simulate classically, so the theorem gives **no** hardness result for any circuit family. What it speaks to is narrower: replacing a crossing by a linear combination of few square networks with thin diagonals.

Related work, for orientation:

- Markov and Shi relate contraction cost to the treewidth of the line graph ([overview and benchmarks](https://arxiv.org/pdf/1807.04599)). That bounds one method of simulation, not all methods.
- Some structured tensor classes treat crossings specially. Planar matchgate techniques handle non-planar networks with [a gadget and a sign factor at each crossing](https://arxiv.org/pdf/0801.2989); see also [Matchgates Revisited](https://theoryofcomputing.org/articles/v010a007/v010a007.pdf). From background knowledge, not re-checked: the fermionic (signed) swap is a matchgate and the plain qubit SWAP is not.
- [The complexity of contracting planar tensor networks](https://arxiv.org/pdf/2001.10204) studies what planarity does and does not buy computationally.

Open: a translation from a circuit contraction model to `IsSquare` / `IsThin`; a version with complex cores; a version with a norm-based error; explicit `δ` and `C`; any statement about contraction cost.

### 6.3 Communication complexity

The bonds cut by a bipartition behave like a message alphabet, and section 3.6 is the usual log-rank style bound. Open: a protocol model whose protocols are exactly such linear combinations of squares, and a reduction with explicit error and size parameters. The counting semantics (Boolean cores, summed) resembles nondeterministic counting more than bounded-error randomness, but no correspondence has been established.

### 6.4 VLSI routing

The classical layout theory (Thompson's area-time bounds, and crossing-number bounds via bisection width, cited here from memory) already prices wire crossings in a grid model by counting wires across a cut. The present theorem is about tensor identities, not geometry: it has no notion of area, time or metal layers. Open: whether any layout model maps onto `IsThin`. Without that, no routing consequence follows.

### 6.5 Research questions worth testing first

1. Is there a direct proof of `¬ CrossingBuilt` for mixed `θ` using ranks of both flattenings at once? If so, it would likely give explicit constants and shorten the development greatly.
2. What `δ` and `C` can be extracted from the existing proof? The statement gives none.
3. Does the result survive with complex bounded cores in `IsSquare`?

A single search for a published bond-dimension lower bound for approximating a crossing did not find one. That is not evidence of novelty; no literature review was done.

## 7. Verification transcript

Run on 2026-12-31 on the build host against prebuilt `.olean` files, with `lake env lean` (no `lake build`):

```
$ lake env lean PlanarCrossingOnly.lean
'planar_crossing_impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
exit 0
$ lake env lean Examples/PlanarCrossingCheck.lean
'PlanarCrossingCheck.crossing_isSquare' depends on axioms: [propext, Classical.choice, Quot.sound]
'PlanarCrossingCheck.crossing_isThin' depends on axioms: [propext, Classical.choice, Quot.sound]
'PlanarCrossingCheck.crossing_not_built' depends on axioms: [propext, Classical.choice, Quot.sound]
'PlanarCrossingCheck.crossing_not_built_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
exit 0
Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
```

Closure size:

```
$ python3 scripts/extract_closure.py --repo . --entry GaussianModel.Foundations.PlanarCrossing.Main --stats-only
Directory                                    Files         Lines
----------------------------------------------------------------
GaussianModel/Foundations/PlanarCrossing        78        12,551
----------------------------------------------------------------
TOTAL                                           78        12,551
DAG height: 9
Max distance from entry: 6
External imports: 1
```

A word search of the 78 files for `sorry`, `admit`, `axiom`, `native_decide` and `unsafe` found nothing.
