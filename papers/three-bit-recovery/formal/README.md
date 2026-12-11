# Formal sources for Sharp dimension-independent bounds for three-bit quantum recovery

The checked targets are EndpointCertified and EndpointStandalone. The executable prints the five operational endpoint statements and verifies the three permitted standard axioms. It then corrupts the claimed constant by one and requires rejection.
## Portable replay

Use Lean 4.19.0 and the Mathlib commit in lakefile.toml. The eight transitive upstream revisions are listed in upstream-manifest.json (Mathlib's package manifest). The kernel project uses original research modules in modules/, with a dependency order in modules.json. The proof-only patch contains context from Mathlib and is distributed with Mathlib-LICENSE.txt. No compiled objects are bundled. Lean and Mathlib are Apache-2.0 projects; dependency terms remain those of each downloaded package.

Run the following from the formal directory. Use a new replay path each time; it must not exist yet. Externally fetching public toolchain dependencies is only required by a reader without an existing matching local environment.

```sh
lake update
lake exe cache get
lake env python3 -B replay.py ./replay-output --jobs 1
```

For an already installed and compiled Mathlib, set LEAN_PATH to its package object directories and use python3 -B replay.py ./replay-output --lean /path/to/lean. Check the reported compiler version and save the output. Peak memory for the long certificate project depends on the target and parallelism.

The local compilation used a prebuilt public Mathlib closure. On this host unmodified Mathlib.Data.Nat.Digits previously terminated with a segmentation fault while checking Nat.ofDigits_eq_sum_mapIdx. The local public closure uses another proof of the identical exported theorem; its audit reports propext, Classical.choice and Quot.sound. The original source is SHA-256 eda826fa0b43df9498b9c1111bc3da1901a44b63eab0786f3e699c51db5adb75 and the locally modified source is a9fb406a9df4e76f22d49822da9780c731000ba2a3b474658c087cb5114f405d. The package pins the upstream source as the normal replay target. alternate-digits.patch supplies the proof-only local change if rebuilding the same public dependency from source; apply it at the root of the pinned Mathlib worktree, before compiling Mathlib. Please record use of this variant when reporting any replay.

The local research-module build finished all 142 modules in a new object directory, with a hash-checked serial continuation after the first 103 completed. Five named endpoints printed only propext, Classical.choice and Quot.sound. Decreasing the proposed mean coefficient by one was rejected. See replay-output.txt. This is an internal rebuild against the documented Mathlib variant.
