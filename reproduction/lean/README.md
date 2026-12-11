# Lean dependencies and a compiler-specific proof substitution

The toolchain is Lean 4.19.0. The Mathlib commit is c44e0c8ee63ca166450922a373c7409c5d26b00b. The individual projects identify their imports and entry points. Use their lakefile, toolchain and recorded manifest in a new checkout. External dependencies are obtained from their upstream repositories under their respective licences. No compiler, prebuilt proof object, or upstream source distribution is included here.

The principal recovery and storage projects were checked internally with a source-built macOS compiler and an upstream object tree. An earlier from-source build of that tree required replacing the proof of Nat.ofDigits_eq_sum_mapIdx in Mathlib.Data.Nat.Digits. The theorem statement was preserved. This does not establish a clean run with the unmodified Mathlib source or on a different host. On a standard installation first try the ordinary pinned dependencies. To reproduce the documented variant, use an isolated checkout of the exact Mathlib commit. From this directory run the following, substituting the disposable checkout path. Existing compiled artifacts for this dependency must be removed or rebuilt when replaying the alternative proof.

```sh
python3 -c "from pathlib import Path; from stage_digits import stage; import sys; stage(Path(sys.argv[1]))" /path/to/disposable/mathlib4
```

The helper accepts only the recorded input hash and checks the output hash before writing. The resulting dependency must be compiled into the object path used by the relevant project's runner. See each manuscript's verification record for the precise scope of new work. Finite examples, supporting identities, paper theorems, and the correspondence to operational models can have different verification status.
