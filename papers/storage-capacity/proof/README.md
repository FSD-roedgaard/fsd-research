# Replaying the delayed parity theorem

Run this directory in isolation. The Lean source names are local to this paper. The project needs Lean 4.19.0, Python 3.9 or later, and Mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The public upstream lock is copied in `mathlib-upstream-manifest.json`. The Lean release and external dependencies retain their own licenses. No upstream binary cache is distributed here.

## Fresh project build

In a disposable checkout with elan, Lake and Git, obtain the public dependencies and use an absent work directory. The first two commands require network access. They do not upload the paper.

```sh
lake update
lake exe cache get
lake env python3 -B replay.py --work "$PWD/checked" --jobs 2
lake env sh -c 'LEAN_PATH="$PWD/checked:$LEAN_PATH" lean DependencyCheck.lean'
```

With the matching toolchain and prebuilt upstream dependencies already installed, the offline equivalent on a POSIX system is

```sh
export LEAN_BIN=/absolute/path/to/lean
export MATHLIB_OLEAN_PATH=/absolute/path/to/upstream-object-root
python3 -B replay.py --work "$PWD/checked" --jobs 2
LEAN_PATH="$PWD/checked:$MATHLIB_OLEAN_PATH" "$LEAN_BIN" DependencyCheck.lean
```

Use a fresh work name on each run. The upstream path may be a colon-separated list and must contain all imported modules, including Mathlib.Analysis.Subadditive. It must not contain old project objects. The replay checks source hashes, compiles all 28 project modules from scratch, prints the endpoint statements and axioms, then tries a deliberately false replacement of the limiting rate. Expected last line is `PASS 28 project modules and 8 final declaration audits`. The diagnostics in `mutation.txt` belong only to the deliberately broken copy. Its type mismatch is expected. A source integrity or dependency failure is not a passing negative control.

## Exact scope

- `Capacity.physical_moment` uses real r ≥ 1 with p = 2r. The decoder has a straight-line circuit on all raw and formal storage inputs. The bias uses uniform raw records and the actual encoder. `Capacity.exact_bank` requires correctness only on the encoder graph and covers 0 < z ≤ 1. Choosing per-mask minima and the extension to arbitrary sparsely supported signs are written steps.
- `C02Compile.feasible` existentially quantifies one list of arbitrary Boolean wires before the universal mask. Each witness uses at most the budget in `C01.Run`. Affine operations and fanout are free. A stored word can be used inside an AND. It cannot select the program for free. `C06Limit.compile_one` carries any such witness to the formal-cube representation on the actual graph.
- `C06.finite` proves the common-budget lower inequality for the operational minimum. `C06.entropy_rate` and `C06.capacity_limit` give the limiting formula for fixed fractions from zero through one half, including the floor in `C03Dense.used`. The transform premise in intermediate bridge statements is discharged in `Conclusion.lean`. `C06.entropy_coefficient` and `C06.rate_coefficient` give the leading right-hand gap coefficient, taking the length limit first.
- The written proofs supply the extension above one half, the finite overhead estimate in the form quoted in the paper, the sparse-length argument, the higher Taylor terms and the other corollaries. The Lean replay does not cover the whole article or establish priority.

## Observed environment and portability

An internal AI-assisted project rebuild on ARM64 Darwin used the source-built Lean 4.19.0 toolchain and a populated upstream object tree. Its eight declaration checks reported only `propext`, `Classical.choice` and `Quot.sound`. The source-built compiler crashed with SIGSEGV when compiling the original Mathlib.Data.Nat.Digits on this machine. A temporary upstream checkout instead used an alternative proof with the same exported type for `Nat.ofDigits_eq_sum_mapIdx`. We recompiled the changed module and Mathlib.Analysis.Subadditive and reused upstream dependencies. No previous project proof object was used.

The optional `DependencyCheck.lean` traverses the constants visited by Lean's axiom collector for each audited endpoint. The eight checks did not visit the changed theorem. The ninth control starts at the theorem itself and reports true. This does not certify the compiler, the entire upstream object tree, or reproducibility on unmodified upstream sources. The standard Lake route uses the original upstream revision. It has not been independently validated.

Only to reconstruct the workaround on a new, disposable copy of the pinned Mathlib sources, run

```sh
python3 -c "from pathlib import Path; from stage_digits import stage; stage(Path('/absolute/path/to/disposable/mathlib'))"
```

This opt-in step verifies the original and replacement file digests, then changes that disposable file. Inspect `NatDigitsProof.lean.inc` first. Rebuild the module and its dependents against that checkout before using the offline instructions. Never run the substitution on a shared installation. The original sources are available at [Mathlib](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b).

Earlier circuit and covering modules are included in this closure. The files CompileUpper, DirectSum, CompileCover and CoveringLift retain the required declarations with narrowed imports or shorter scopes. The numerical value of the limiting rate is itself proved in this build. Human assessment of correspondence to the intended model remains welcome.
