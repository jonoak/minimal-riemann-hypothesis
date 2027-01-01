# Multi-kernel verification report

## Result

| Target | `leanchecker --fresh` (whole environment) | `nanoda` (named theorems and their dependencies) |
|---|---|---|
| `MinimalRH` | pass, 1:09:59, 7,780,256 kB peak (Host A) | pass, 112,923 declarations, 1:22.16 |
| `Verify` | pass, 32:04.67, 9,200,064 kB peak (Host B) | pass, 121,463 declarations, 1:24.92 |
| `Examples.SmokeCheck` | pass, 31:41.11, 9,116,344 kB peak (Host B) | pass, 112,924 declarations, 1:14.29 |
| `PlanarCrossingOnly` (`planar_crossing_impossible`) | not run | pass, 33,385 declarations, 0:10.16 (Host A) |
| `Examples` (22 named theorems across `DirichletGRH`, `PrimesInAP`, `AnalyticConsequences`, `MillerPrimality`, `DedekindAndMobius`) | not run | pass, 124,122 declarations, 1:20.06 (Host A) |
| `Examples.ArtinKummerGRH` (7 named theorems: cyclotomic, Kummer splitting-field, quadratic Dedekind GRH, quadratic-residue prime race, Dirichlet AP) | not run | pass, 122,272 declarations, 0:43.73 (Host B) |

All exit codes are 0. `nanoda` permitted only `propext`, `Classical.choice` and `Quot.sound`, with a hard error on any other axiom.

## What differs from the plan

* `lean4checker` is deprecated. It was merged into Lean as `leanchecker` (toolchain 4.28.0 onward), so the main runs use the `leanchecker` shipped with 4.34.1.
* The old `lean4checker` was built, patched and passed the negative controls, but **was not run on `MinimalRH`, `Verify` or `Examples.SmokeCheck`** because `leanchecker` is its direct successor in the 4.34.1 toolchain.
* `Verify` and `Examples.SmokeCheck` fresh replays were run on Host B (20 threads, 235 GB RAM) after stopping an earlier Host A `Verify` replay before completion.
* `nanoda` was not run on the whole environment, only on the dependency closure of the named theorems.
* The first `nanoda` run on `Verify` hit a 560-second timeout wrapper; the figures here are from the completed rerun.

## Versions

| Item | Version |
|---|---|
| Lean | 4.34.1, commit `5045d0056413266e57c625dcd7c365b10e377c52` |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| `leanchecker` binary (both hosts) | SHA-256 `ccef1bfe9bfeecea65137d94a69033c1a89f360711f50fa3178e7ba3e696fcbe` |
| `lean4checker` | `91a7f0e8e9dffe927089f5a6edcfeeb8a0e07709` plus the patch below |
| `lean4export` | tag `v4.34.0`, `076e8e57707e813375e8f9da8bf989799ace9680`, toolchain file set to 4.34.1 |
| `nanoda_lib` | 0.4.33, `7aa17cf6d5aca6a298db935f5a317076db2d1e25` |
| Rust | 1.101.0 (`4fe83d837` 2026-12-22), installed with rustup inside `~/kernel-checkers` only |

Hosts: Host A (Xeon E5-2670, 14 threads, 19 GB RAM) and Host B (Xeon Platinum 8568Y+, 20 threads, 235 GB RAM).

### Same inputs on both hosts

Checked after the Host B runs, comparing the two build trees:

* all 652 project `.olean` files are byte-identical (652 common, 0 differ);
* the combined hash of `GaussianModel`, `MinimalRH.lean`, `Verify.lean` and `Examples/SmokeCheck.lean` sources is `c778c29a498dce4630e7b1ed7900cc4ccca248487f7bc3a434f89feda755b9e8` (both hosts match);
* toolchain, Mathlib commit and `leanchecker` binary hash match.

Dependency `.olean` files (Mathlib and others) were not hash-compared between hosts. On Host A, `sha256sum -c` against the hashes taken before the runs reported no change in any project `.olean`.

## Build notes

Commands, run in `~/kernel-checkers` on Host A with `$HOME/.elan/bin` on `PATH`:

```bash
git clone https://github.com/leanprover/lean4checker.git
cp -r lean4checker lean4checker-port   # set lean-toolchain to leanprover/lean4:v4.34.1
(cd lean4checker-port && lake build lean4checker)
git clone https://github.com/leanprover/lean4export.git
(cd lean4export && git checkout v4.34.0 && echo leanprover/lean4:v4.34.1 > lean-toolchain && lake build lean4export)
git clone https://github.com/ammkrn/nanoda_lib.git
export RUSTUP_HOME=$PWD/rustup CARGO_HOME=$PWD/cargo
sh rustup-init.sh -y --no-modify-path --profile minimal   # from https://sh.rustup.rs
(cd nanoda_lib && $CARGO_HOME/bin/cargo build --release)
```

Unpatched `lean4checker` fails on 4.34.1 because `addDeclCore` gained a `maxRecDepth` argument. Full patch:

```diff
diff --git a/Lean4Checker/Replay.lean b/Lean4Checker/Replay.lean
index 683aa50..8d68ba0 100644
--- a/Lean4Checker/Replay.lean
+++ b/Lean4Checker/Replay.lean
@@ -62,7 +62,7 @@ def throwKernelException (ex : Kernel.Exception) : M Unit := do
 
 /-- Add a declaration, possibly throwing a `Kernel.Exception`. -/
 def addDecl (d : Declaration) : M Unit := do
-  match (← get).env.addDeclCore 0 d (cancelTk? := none) with
+  match (← get).env.addDeclCore 0 0 d (cancelTk? := none) with
   | .ok env => modify fun s => { s with env := env }
   | .error ex => throwKernelException ex
 
diff --git a/Lean4CheckerTests/AddFalse.lean b/Lean4CheckerTests/AddFalse.lean
index 6092c4e..1587222 100644
--- a/Lean4CheckerTests/AddFalse.lean
+++ b/Lean4CheckerTests/AddFalse.lean
@@ -4,7 +4,7 @@ open Lean in
 run_elab
   modifyEnv fun env => Id.run do
     let decl := .thmDecl { name := `false, levelParams := [], type := .const ``False [], value := .const ``False [] }
-    let .ok env := env.addDeclCore (doCheck := false) 0 decl none |
+    let .ok env := env.addDeclCore (doCheck := false) 0 0 decl none |
       let _ : Inhabited Environment := ⟨env⟩
       unreachable!
     env
diff --git a/lean-toolchain b/lean-toolchain
index ccec351..ba8ebf2 100644
--- a/lean-toolchain
+++ b/lean-toolchain
@@ -1 +1 @@
-leanprover/lean4:v4.29.0-rc8
+leanprover/lean4:v4.34.1
```
## Negative controls

These show that a pass is informative. Commands ran from `lean4checker-port`.

| Forged input | `leanchecker` | `leanchecker --fresh` | `lean4checker` | `lean4checker --fresh` | `nanoda` |
|---|---|---|---|---|---|
| `AddFalse` (unchecked proof of `False`) | rejected, 1 | rejected, 1 | rejected, 1 | rejected, 1 | rejected, 101 |
| `ReplaceAxiom` (`propext` redefined as `False`) | rejected, 1 | rejected, 1 | rejected, 1 | rejected, 1 | not run |

Verbatim `leanchecker` output for `AddFalse`:

```text
leanchecker found a problem in Lean4CheckerTests.AddFalse
uncaught exception: while replaying declaration 'false':
(kernel) declaration type mismatch, 'false' has type
  Prop
but it is expected to have type
  False
exit=1
```

`nanoda` output for `AddFalse` (exit 101):

```text

thread 'thread_0' (2302216) panicked at src/tc.rs:1006:71:
assertion failed: self.def_eq(u, v)
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
```

Caution for anyone scripting `nanoda`: on an empty export file it printed `Checked 0 declarations` and exited 0. Check the declaration count, not only the exit code.

## `leanchecker --fresh` runs

Each was run from the project root under `/usr/bin/time -v`:

```bash
lake env leanchecker -v --fresh MinimalRH
lake env leanchecker -v --fresh Verify
lake env leanchecker -v --fresh Examples.SmokeCheck
```

```text
### leanchecker-fresh-MinimalRH.log
start: 2026-12-31T23:18:39Z
load: 2.91 2.14 4.48 13/1500 2302301
cmd: lake env leanchecker -v --fresh MinimalRH
replaying MinimalRH with --fresh
exit: 0
### leanchecker-fresh-MinimalRH.time (selected lines)
	Command being timed: "lake env leanchecker -v --fresh MinimalRH"
	User time (seconds): 4015.29
	System time (seconds): 74.36
	Elapsed (wall clock) time (h:mm:ss or m:ss): 1:09:59
	Maximum resident set size (kbytes): 7780256
	Exit status: 0
### amd-leanchecker-fresh-Verify.log
replaying Verify with --fresh
### amd-leanchecker-fresh-Verify.time (selected lines)
	Command being timed: "lake env leanchecker -v --fresh Verify"
	User time (seconds): 1855.28
	System time (seconds): 19.09
	Elapsed (wall clock) time (h:mm:ss or m:ss): 32:04.67
	Maximum resident set size (kbytes): 9200064
	Exit status: 0
### amd-leanchecker-fresh-Examples.SmokeCheck.log
replaying Examples.SmokeCheck with --fresh
### amd-leanchecker-fresh-Examples.SmokeCheck.time (selected lines)
	Command being timed: "lake env leanchecker -v --fresh Examples.SmokeCheck"
	User time (seconds): 1831.75
	System time (seconds): 18.06
	Elapsed (wall clock) time (h:mm:ss or m:ss): 31:41.11
	Maximum resident set size (kbytes): 9116344
	Exit status: 0
```

## `lean4export` and `nanoda` runs

The `cmd:` line in each log is the exact command. The three JSON configs differ only in export path and `pp_declars`. The `Verify` one:

```text
{"export_file_path":"$KERNEL_CHECKERS/nanoda/Verify.ndjson","num_threads":8,"stack_size_bytes":268435456,
"permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,
"nat_extension":true,"string_extension":true,"pp_declars":["riemann_hypothesis","hecke_riemann_hypothesis"],"pp_to_stdout":true,"print_success_message":true}
```

```text
### export-MinimalRH.log
start: 2026-12-31T23:32:20Z
load: 1.99 3.89 4.96 2/1241 2308185
cmd: bash -c lake env $KERNEL_CHECKERS/lean4export/.lake/build/bin/lean4export MinimalRH -- minimal_riemann_hypothesis > $KERNEL_CHECKERS/nanoda/MinimalRH.ndjson
exit: 0
### export-MinimalRH.time (selected lines)
	Command being timed: "bash -c lake env $KERNEL_CHECKERS/lean4export/.lake/build/bin/lean4export MinimalRH -- minimal_riemann_hypothesis > $KERNEL_CHECKERS/nanoda/MinimalRH.ndjson"
	User time (seconds): 144.18
	System time (seconds): 14.47
	Elapsed (wall clock) time (h:mm:ss or m:ss): 2:42.24
	Maximum resident set size (kbytes): 7719324
	Exit status: 0
### nanoda-MinimalRH.log
start: 2026-12-31T23:35:02Z
load: 2.18 3.14 4.49 2/1241 2309092
cmd: $KERNEL_CHECKERS/nanoda_lib/target/release/nanoda_bin $KERNEL_CHECKERS/nanoda/MinimalRH.json
theorem minimal_riemann_hypothesis : RiemannHypothesis := _

axiom propext {a b : Prop} : Iff a b → Eq a b

axiom Quot.sound.{u} {α : Sort u} {r : α → α → Prop} {a b : α} : r a b → Eq (Quot.mk r a) (Quot.mk r b)

axiom Classical.choice.{u} {α : Sort u} : Nonempty α → α

Checked 112923 declarations with no errors
exit: 0
### nanoda-MinimalRH.time (selected lines)
	Command being timed: "$KERNEL_CHECKERS/nanoda_lib/target/release/nanoda_bin $KERNEL_CHECKERS/nanoda/MinimalRH.json"
	User time (seconds): 342.96
	System time (seconds): 3.85
	Elapsed (wall clock) time (h:mm:ss or m:ss): 1:22.16
	Maximum resident set size (kbytes): 1591836
	Exit status: 0
### export-Verify.log
start: 2026-12-31T23:36:24Z
load: 5.92 3.90 4.63 2/1240 2309544
cmd: bash -c lake env $KERNEL_CHECKERS/lean4export/.lake/build/bin/lean4export Verify -- riemann_hypothesis hecke_riemann_hypothesis > $KERNEL_CHECKERS/nanoda/Verify.ndjson
exit: 0
### export-Verify.time (selected lines)
	Command being timed: "bash -c lake env $KERNEL_CHECKERS/lean4export/.lake/build/bin/lean4export Verify -- riemann_hypothesis hecke_riemann_hypothesis > $KERNEL_CHECKERS/nanoda/Verify.ndjson"
	User time (seconds): 191.25
	System time (seconds): 15.70
	Elapsed (wall clock) time (h:mm:ss or m:ss): 3:58.80
	Maximum resident set size (kbytes): 7895080
	Exit status: 0
### nanoda-Verify.log
start: 2026-12-31T23:51:09Z
load: 1.18 2.24 3.82 2/1241 2315345
cmd: $KERNEL_CHECKERS/nanoda_lib/target/release/nanoda_bin $KERNEL_CHECKERS/nanoda/Verify.json
theorem riemann_hypothesis : RiemannHypothesis := _

theorem hecke_riemann_hypothesis : GaussianFoundations.Statement.RiemannHypothesis := _

axiom propext {a b : Prop} : Iff a b → Eq a b

axiom Quot.sound.{u} {α : Sort u} {r : α → α → Prop} {a b : α} : r a b → Eq (Quot.mk r a) (Quot.mk r b)

axiom Classical.choice.{u} {α : Sort u} : Nonempty α → α

Checked 121463 declarations with no errors
exit: 0
### nanoda-Verify.time (selected lines)
	Command being timed: "$KERNEL_CHECKERS/nanoda_lib/target/release/nanoda_bin $KERNEL_CHECKERS/nanoda/Verify.json"
	User time (seconds): 400.37
	System time (seconds): 5.42
	Elapsed (wall clock) time (h:mm:ss or m:ss): 1:24.92
	Maximum resident set size (kbytes): 1675488
	Exit status: 0
### export-SmokeCheck.log
start: 2026-12-31T23:52:34Z
load: 5.60 3.20 4.00 2/1243 2315825
cmd: bash -c lake env $KERNEL_CHECKERS/lean4export/.lake/build/bin/lean4export Examples.SmokeCheck -- critical_strip_zeros_on_half_line > $KERNEL_CHECKERS/nanoda/SmokeCheck.ndjson
exit: 0
### export-SmokeCheck.time (selected lines)
	Command being timed: "bash -c lake env $KERNEL_CHECKERS/lean4export/.lake/build/bin/lean4export Examples.SmokeCheck -- critical_strip_zeros_on_half_line > $KERNEL_CHECKERS/nanoda/SmokeCheck.ndjson"
	User time (seconds): 136.35
	System time (seconds): 19.74
	Elapsed (wall clock) time (h:mm:ss or m:ss): 3:10.89
	Maximum resident set size (kbytes): 8113592
	Exit status: 0
### nanoda-SmokeCheck.log
start: 2026-12-31T23:55:45Z
load: 2.64 2.97 3.77 2/1242 2316868
cmd: $KERNEL_CHECKERS/nanoda_lib/target/release/nanoda_bin $KERNEL_CHECKERS/nanoda/SmokeCheck.json
theorem critical_strip_zeros_on_half_line (s : Complex) (hz : Eq (riemannZeta s) (OfNat.ofNat 0))
  (h0 : LT.lt (OfNat.ofNat 0) (Complex.re s)) (h1 : LT.lt (Complex.re s) (OfNat.ofNat 1)) :
  Eq (Complex.re s) (HDiv.hDiv (OfNat.ofNat 1) (OfNat.ofNat 2)) :=
  _

axiom propext {a b : Prop} : Iff a b → Eq a b

axiom Quot.sound.{u} {α : Sort u} {r : α → α → Prop} {a b : α} : r a b → Eq (Quot.mk r a) (Quot.mk r b)

axiom Classical.choice.{u} {α : Sort u} : Nonempty α → α

Checked 112924 declarations with no errors
exit: 0
### nanoda-SmokeCheck.time (selected lines)
	Command being timed: "$KERNEL_CHECKERS/nanoda_lib/target/release/nanoda_bin $KERNEL_CHECKERS/nanoda/SmokeCheck.json"
	User time (seconds): 342.68
	System time (seconds): 3.00
	Elapsed (wall clock) time (h:mm:ss or m:ss): 1:14.29
	Maximum resident set size (kbytes): 1586268
	Exit status: 0
```

Export files:

```text
d69ed35ecae31217b675fe73c975e1e123988b7471fcd5eafb88fe82dee97a64  MinimalRH.ndjson
c5f05e99785cdfb152484a157eb44dc37ea8bea4d1b35c866c08e1c75b4c113c  SmokeCheck.ndjson
3c6a384902bfd928641942c3a53bcc434753f32d257743eaa29e746b7d5ddc09  Verify.ndjson
  23790346 1296716299 MinimalRH.ndjson
  23790969 1296749620 SmokeCheck.ndjson
  25642048 1399077465 Verify.ndjson
  73223363 3992543384 total
```

## What this does and does not guarantee

`leanchecker --fresh` replays the constants of a module and all its imports into an empty environment through the Lean kernel. It catches declarations that were put into an `.olean` without passing the kernel, including by metaprogramming.

Limits:

* It uses the same kernel code as the build, so it does not protect against a kernel bug. `nanoda`, an independent implementation in Rust, covers that for the named theorems.
* It skips `unsafe` and `partial` constants.
* It accepts whatever axioms the environment declares. The axiom restriction here comes from `nanoda` (and from `#print axioms`).
* It does not detect a changed `.olean` that is still well typed, such as a weakened definition or statement, and it does not show that the `.olean` files were built from the sources in the repository.
* No checker says whether a formal statement means what a reader thinks it means. `nanoda` printed the statements as `minimal_riemann_hypothesis : RiemannHypothesis`, `riemann_hypothesis : RiemannHypothesis` and `hecke_riemann_hypothesis : GaussianFoundations.Statement.RiemannHypothesis`; the definitions behind those names still need human reading.
