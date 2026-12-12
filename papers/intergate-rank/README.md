# Intergate rank, Walsh norm, and multiplicative complexity

The manuscript is [main.pdf](main.pdf). Run `pdflatex -halt-on-error main.tex` twice to rebuild it from the self-contained AMS source. Only the application in Section 3 uses an estimate from the accompanying [storage paper](../storage-capacity/main.pdf).

## Finite tests

Run from this directory under Python 3.10 or later, without optimized mode. Both programs use only the standard library. The recorded test environment was CPython 3.13.12.

```sh
set -eu
python3 -B checks/check.py > actual.json
cmp actual.json checks/expected.json
python3 -B checks/sample.py > sample.txt
cmp sample.txt checks/sample-expected.txt
```

Both comparisons should be silent. The first program checks all 66,067 dependency matrices paired with output coefficient vectors through four AND gates. The enumeration includes redundant gates. It checks actual Walsh transforms and algebraic degrees on 998 lifted instances and verifies bent examples at half-dimensions 3 through 8. A two-gate counterexample rejects the stronger squared factor 1/2. The second program checks 576 fixed-seed circuits on six inputs through eight gates. Its output counts the circuits, the 32,704 activation strings considered and the 5,196 feasible strings. The finite enumeration covers only intergate dependencies and output weights exhaustively through four gates. It does not exhaust the affine operand choices.

## Formal scope and replay

The source [Activation.lean](proof/sources/Activation.lean) proves an estimate for an abstract activation tree and the squared penalty for a tree satisfying the specified counters. The circuit-to-tree argument, degree estimate, lower bounds and storage application have written proofs. Independent mathematical validation remains outstanding.

Use Lean 4.19.0 and Mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. External dependencies retain their own licenses. Run the following commands from this paper directory, in a disposable checkout with elan, Lake and Git. The first two Lake commands fetch public dependencies.

```sh
cd proof
lake update
lake exe cache get
lake env python3 -B replay.py --work "$PWD/checked" --jobs 1
```

The POSIX offline alternative, from `proof`, is

```sh
export LEAN_BIN=/absolute/path/to/lean
export MATHLIB_OLEAN_PATH=/absolute/path/to/upstream-object-root
python3 -B replay.py --work "$PWD/checked" --jobs 1
```

Use an absent work directory each time. The upstream path must provide all Mathlib dependencies and contain no previous project objects. Expect the terminal line `PASS 1 project modules and 2 final declaration audits`. The replay appends a deliberate mutation, replacing the squared factor 17/24 with 1/2 in a temporary copy. Expect a type mismatch in that copy alone. Rejection by the current proof alone would not refute a stronger claim. The explicit circuit in Section 1 provides that refutation.

The internal replay [log](proof/build-log.txt) records a fresh Lean build of the project source on ARM64 Darwin against prebuilt upstream objects. Both declarations use only `propext`, `Classical.choice` and `Quot.sound`. The shared upstream tree included an alternative proof of one unchanged Mathlib digit lemma. The scope and the compiler failure on the original module are documented [with the companion paper](../storage-capacity/proof/README.md). The ordinary Lake path uses upstream sources as published. It has not been independently reproduced. No upstream binaries are distributed.
