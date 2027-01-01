# MI300X GPU Mathematical Compute Lab

Hardware: AMD Instinct MI300X (gfx942, 304 CUs, 205.8 GB HBM3 reported by rocm-smi). Container `rocm/pytorch:rocm10.2.0_ubuntu26.04_py3.14_pytorch_release_2.15.0` (PyTorch 2.15.0+rocm10.2.0), kernels built with `hipcc -O3 --offload-arch=gfx942`. Run date 2027-01-01.
Raw data: `results/*.json`, `results/telemetry.jsonl` (rocm-smi every ~0.2 s), `results/telemetry_summary.json`. Plots: `plots/`.

## Live rocm-smi telemetry (measured, per phase window)

| Phase | samples | GPU busy mean / max % | power mean / max W | VRAM peak GB (of 205.8) | temp max C |
|---|---|---|---|---|---|
| E1 (a) exact SVD ranks k=2..7 | 230 | 91.9 / 100 | 372.8 / 751 | 9.9 | 76 |
| E1 matmul reference | 6 | 40.7 / 100 | 415.3 / 742 | 6.5 | 56 |
| E1 (b) Adam + L-BFGS fits | 1328 | 97.2 / 100 | 428.9 / 752 | 9.2 | 76 |
| E2 Sweep A witness (10^8) | 4 | 61.0 / 98 | 273.2 / 378 | 1.1 | 41 |
| E2 Sweep B Wieferich (2x10^8) | 10 | 83.1 / 100 | 395.8 / 734 | 0.9 | 53 |
| E3 Sweep A Hall (10^9) | 1 | 1.0 / 1 | 210 / 210 | 0.8 | 41 |
| E3 Sweep B sieve + AP analysis | 6 | 39.2 / 98 | 235.2 / 262 | 1.4 | 42 |

Caveat: the number-theory kernels are very short (Miller 47 ms, Hall 4.6 ms), so rocm-smi polling (about 5 Hz) catches few or no samples inside them. The Hall row is a single sample taken around a 4.6 ms kernel and says nothing about its true occupancy. Sustained high utilisation (97% mean for 370 s) only occurred in Engine 1 part (b). Peak VRAM was 9.9 GB, so the 192 GB capacity was never the constraint for any of these problems.

## Engine 1: PlanarCrossing tensor network (`planar_crossing_gpu.py`)

Lean source: `GaussianModel/Foundations/PlanarCrossing/Defs.lean`. Important: Lean's `IsSquare` has `Bool` factors combined with Boolean AND. Part (a) is exact linear algebra on the real crossing tensor. Part (b) is a continuous real-valued relaxation (ordinary products), so its error is a lower bound on what Boolean factors could reach at the same bond dimensions, and says nothing by itself about the Boolean `IsSquare` or about `CrossingBuilt`.

**(a) Exact SVD ranks, k = 2..7 (up to 128^4 = 268,435,456 entries, 1.07 GB fp32; fp64 for k<=6, fp32 for k=7).**
All 18 (k, bipartition) cases match the analytic prediction:
- `(0,1)|(2,3)`: rank N^2 = 4^k, all singular values exactly 1 (entanglement entropy ln N^2).
- `(0,3)|(1,2)`: rank N^2, all singular values 1.
- `(0,2)|(1,3)`: rank 1, single singular value N.
The k=7 full SVDs of the 16384 x 16384 matrices took 14.3 s, 13.8 s and 28.2 s.

**(b) Fits** (`results/planar_crossing.json`, `plots/planar_crossing_curve.png`): perimeter bonds ab=bc=cd=da=P, diagonal bonds ac=bd=dd, best of 2 to 3 seeds, Adam then L-BFGS, fp32 without TF32. 30 configurations, 4,635 TFLOP in 370 s, sustained 12.5 TFLOPS (reference matmul on this host: fp32 116, fp64 72, TF32 315, bf16 618 TFLOPS; the small contractions here are far below matmul peak).
Exact rank floor: cutting the ring {A,B}|{C,D} crosses bc, da, ac, bd and {A,D}|{B,C} crosses ab, cd, ac, bd, and every singular value of those flattenings is 1, so by Eckart-Young the relative Frobenius error is at least sqrt(1 - r/N^2) with r the smaller product of crossed bonds (capped at N^2).
- Where the rank floor is above zero the optimizer reaches it or comes close: k=3, P=3, dd=2: fit 0.661 vs floor 0.661; k=5, P=6, dd=4: fit 0.710 vs floor 0.661.
- Once the bond product reaches N^2 the floor is 0 and fits drop by several orders of magnitude (k=3, P=3, dd=4: 3.2e-7; k=4, P=8, dd=4: 9.6e-6; k=5, P=16, dd=4: 2.8e-4).
- Larger diagonal bonds gave worse errors after the drop (for example k=5, P=16: 2.8e-4 at dd=4, 6.5e-5 at dd=8, 9.3e-3 at dd=32). This is an optimization/fp32 floor, not a representational limit, since the floor is 0 there. One tight case failed outright: k=4, P=4, dd=4 has bond product exactly N^2 = 256, floor 0, but the fit stayed at 0.308, so zero-slack exact solutions were not found from random starts.
- Max-entry error tracks the Frobenius error (for example 6.0e-5 at k=5, P=16, dd=8).

## Engine 2: Miller witness and Wieferich sweeps (`miller_wieferich.hip`, `run_miller_wieferich.py`)

Mirrors `Examples/MillerPrimality.lean` (`isStrongProbablePrime`, a not a unit means failure) and `NonWieferichPrimes.lean`. 128-bit `__uint128_t` modular multiplication on all 304 CUs.

**Sweep A.** 44,238,545 odd composites up to 10^8 (matches 5*10^7 odd numbers minus 1 minus 5,761,454 odd primes). GPU kernel 46.6 ms (1.04 s total including sieve and copy), 948 million composites/s (kernel throughput). Cross-checks: 20,000 random composites plus the first 50,000 composites recomputed in pure Python from the Lean definition, 0 mismatches.
- Largest witness: w = 7 at n = 25,326,001 (the only one); histogram w=2: 44,238,057; w=3: 467; w=5: 20; w=7: 1 (no w=4 or 6 occurs).
- Next largest: w = 5 at 1,373,653, 1,530,787 and 18 others (top 20 table in JSON).
- Largest w/(ln n)^2 is 0.414 at n = 9 (w=2); then 15 (0.273), 21 (0.216), 25 (0.193). Among n > 10^3 the ratio is at most about 0.06. Bach's bound 2(ln n)^2 is never approached (max ratio 0.414 against 2).

**Sweep B.** All 11,078,937 primes up to 2x10^8 (including p=2) times bases {2,3,5,6,7,10,11,13} = 88.6 million pairs, kernel 0.98 s (90 Mpairs/s). 20 hits in total, non-Wieferich fraction 0.99999977:
- base 2: 1093, 3511; base 3: 11, 1006003; base 5: 2, 20771, 40487, 53471161; base 6: 66161, 534851, 3152573; base 7: 5, 491531; base 10: 3, 487, 56598313; base 11: 71; base 13: 2, 863, 1747591.
- Self-check: every classical hit listed in the assignment was found, no extra hits appeared. The p=2 hits for bases 5 and 13 follow the literal definition a^(p-1) = 1 mod p^2. My first draft of the expected list wrongly had 491 for base 7; the true value is 491531, corrected in the script, and the result did not change.

## Engine 3: Hall near-misses and primes in APs (`hall_primes_ap.hip`, `run_hall_primes_ap.py`)

Mirrors `PillaiAndHall.lean` (Hall: |x^3 - y^2| >= C x^(1/2 - eps) under abc) and `PrimesInAP.lean` (pi(x;q,a) - pi(x)/phi(q) = O(x^(1/2+eps))).

**Sweep A.** Every x in [1, 10^9] in exact `__int128` arithmetic: floor sqrt of x^3 fixed up exactly, nearest of floor/ceil (the minimum over y-1, y, y+1), squares x^3 = y^2 excluded (31,622 such x). Kernel 4.62 ms, 216 billion integers/s. The 48 candidates with ratio < 3 were re-verified with Python big integers, 0 mismatches.
Top near-misses by |x^3 - y^2| / sqrt(x):

| x | y | abs diff | ratio |
|---|---|---|---|
| 28187351 | 149651610621 | 1090 | 0.205 |
| 5234 | 378661 | 17 | 0.235 |
| 720114 | 611085363 | 225 | 0.265 |
| 8158 | 736844 | 24 | 0.266 |
| 939787 | 911054064 | 307 | 0.317 |
| 367806 | 223063347 | 207 | 0.341 |
| 2 | 3 | 1 | 0.707 |
| 384242766 | 7531969451458 | 14668 | 0.748 |

The full top 25 is in `results/hall_primes_ap.json`. Self-checks pass: 5234 gives 17, 28187351 gives 1090, 384242766 gives 14668. Nothing sharper than 0.205 exists below 10^9; the running record holders are x=2, 5234, 28187351 (so 384242766 is a known near-miss but not a record). Hall's conjecture with constant C = 1 is consistent with this data; this is numerical evidence only.

**Sweep B.** Primes up to 10^8 (5,761,455, sieve kernel 612 ms), per-class counts and character sums accumulated on the GPU with PyTorch cumsum at every prime (so the sup over x is exact), plus 4 checkpoints per decade. For q = 4 the character is chi_{-4}, for q = 12 it is the Kronecker symbol (12/.), for q = 3, 5, 7, 11 the Legendre symbol.

| q | sup over classes of abs E(x)/sqrt(x) (at x) | sup abs (sum chi(p))/sqrt(x) (at x) |
|---|---|---|
| 3 | 0.671 (5) | 0.894 (5) |
| 4 | 0.577 (3) | 0.603 (11) |
| 5 | 0.530 (2) | 1.155 (3) |
| 7 | 0.589 (2) | 0.707 (2) |
| 11 | 0.636 (2) | 0.707 (2) |
| 12 | 0.378 (7) | 0.756 (7) |

All suprema occur at x <= 11, so they reflect tiny x. At the checkpoints from x = 10^5 to 10^8 every ratio is below about 0.17 (see `plots/primes_ap_sqrt_envelope.png`), consistent with square-root cancellation. This is a computation, not a proof of GRH.

## Honest limits
- Run times of Engines 2 and 3 are milliseconds to seconds, so "GPU busy %" from polling is coarse (see caveat above).
- Engine 1 (b) is a real-valued relaxation; error floors above the Eckart-Young bound at large dd are optimizer artifacts; no claim is made about Boolean `IsSquare`.
- `witness.bin` and `primes.u32` intermediates were deleted from the host after analysis (they regenerate in under 1 s each).
