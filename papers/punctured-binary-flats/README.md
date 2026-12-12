# Entropy bounds for punctured binary flats

R. B. Rødgaard · Foundational Scientific Discovery, Nuuk, Greenland

A set in a binary vector space contains all seven other points of some affine three-flat at each anchor. The paper improves the lower exponent from the Blokhuis–Lev comparison of 3/8 to 5/13. The unrestricted upper exponent remains 3/7. The exponent is exactly 3/7 under the separate condition of sublinear communication for exact deterministic split validation. The unrestricted bounds transfer to storage for all binary parity requests with seven fixed reads and one static substitution.

## Reproduction

Run these commands in this directory. Work on a copy to preserve the distributed files.

1. Build the preprint by running `pdflatex -halt-on-error main.tex` three times with an AMS LaTeX installation. The bibliography is in `references.tex`. The supplied PDF was built with an offline pdfTeX engine. Engine metadata and line breaks can vary.
2. Run `python3 checks/run.py` with standard CPython 3.13.12 and assertions enabled. It compares four fresh exact outputs against their matching text files. The final line should report that a false strengthened entropy bound was rejected. This control mutates an in-memory copy only. The four scripts cover seeded finite laws, low-dimensional affine ranks, conditional-copy arithmetic, rank factorizations of conditional distributions, the support trimming constants and all 65,536 dictionaries in dimension four. They select one available witness per eligible outside point in that enumeration.
3. Use Lean 4.19.0 and a built mathlib4 checkout. The target source is [mathlib4 c44e0c8e](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b), using the dependency revisions in its manifest. In a matching checkout, `lake build Mathlib.Algebra.Field.Basic Mathlib.Algebra.Order.Field.Defs Mathlib.Algebra.Order.Ring.Unbundled.Basic` prepares the imports. This step may need access to upstream packages. Lean and mathlib remain external dependencies.

```sh
export MATHLIB_DIR=/absolute/path/to/mathlib4
export LEAN=/absolute/path/to/lean-4.19.0/bin/lean
sh lean/replay.sh
```

Compare with `lean/replay.txt`. The last line should read `PASS Flats Lean replay`. The internal replay rebuilt the eight local modules using previously built compatible mathlib objects. It did not rebuild the upstream library or authenticate a fresh checkout.

## Scope

`Flats.cube_list` proves the three-direction non-strict entropy inequality for positive normalized finite weighted lists, directions determined by the anchor and additive in the index, and a scalar logarithm satisfying its product identity and tangent upper bound. In ordinary mathematics use natural logarithms and divide both sides by ln 2. That analytic instantiation is outside the Lean proof. See `lean/README.md` for the map of partial results. The full recurrence, finite dictionary factor, strictness, coding reduction, affine, split-validity and limiting arguments are written proofs. The checks do not settle the exact exponent or establish priority.

R. B. Rødgaard directed the research. Generative AI carried out extensive exploration, proof development, programming, computation, formalization, literature analysis and drafting. The checks are internal. Independent academic review is outstanding.
