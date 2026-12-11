# Replaying the Lean statements

The fresh internal run completed 82 project modules and five final declarations. Each audited declaration uses only propext, Classical.choice and Quot.sound, or a subset. The deliberate false statement was rejected. Theorem-audit and mutation transcripts are included.

Declarations cover the six-pair and all-length three-cell frontiers, promised one-helper removal, the binary pair one-helper equivalence, and a finite quadratic-specialization strong converse. The general menu, weighted extension, subcube proof and the complete interval comparison in the article are not all expressed by these five signatures.

## Standard environment

Use Lean 4.19.0 and the Mathlib revision in lakefile.toml. The exact upstream transitive versions are listed in mathlib-upstream-manifest.json. Elan, Git and Python 3.9 or newer are needed. The dependency fetch requires authorized access to the public repositories. Upstream toolchains and libraries retain their own licenses. This package redistributes project sources and a replacement proof snippet only. No compiled upstream artifacts are required from the authors.

From this formal directory, on a system with an empty destination directory name available, run

```sh
lake update
lake exe cache get
lake env python3 -B replay.py --work /tmp/lean-reproduction-new --jobs 2
```

The destination must be absent at launch. The runner checks source hashes, constructs the project import DAG and compiles every selected source, then prints the theorem statements and their transitive axioms and rejects the supplied mutation. Use a new destination for each replay. With a prebuilt, matching Mathlib object tree, substitute an ordinary Python invocation with `--lean /path/to/lean --public-path /path/to/upstream/oleans`. Use only upstream objects on that path. `--prepare-only` stages files without proof checking.

## Recorded environment

The internal run used the ARM64 Lean 4.19.0 compiler with an upstream-only object tree. In building the common dependency environment, the original proof of Nat.ofDigits_eq_sum_mapIdx triggered SIGSEGV on this compiler. A separate upstream tree used a replacement proof of the same exported theorem. Original and derived SHA-256 digests are encoded in stage_digits.py. To reproduce the substitution on a disposable checkout of the pinned Mathlib revision run `python3 -c "from pathlib import Path; from stage_digits import stage; stage(Path('/path/to/disposable/mathlib'))"` from here, then rebuild Mathlib and all transitive dependents against that checkout. Do not apply the patch to a shared source tree. The standard command above uses the original upstream revision. The supplied transcripts are internal observations. A clean build with unchanged upstream sources on an independent machine remains outstanding.

## Declarations

- `C03.SixOptimal.six_product_frontier`
- `C03.SixOptimal.all_lengths_three_cells`
- `C03DomainHelper.remove_helper_on_domain`
- `C01.pair_single_cache_iff`
- `C04FiberQuad.joint_strong_converse`
