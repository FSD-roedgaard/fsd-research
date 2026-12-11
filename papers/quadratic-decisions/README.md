# When does the square-root measurement preserve every quadratic Bayes decision?

Use ordinary Python with assertions enabled. Run commands from the paper directory. All tests are internal reproductions. The PDF is built from main.tex and its included TeX sources. From a standard TeX installation run pdflatex twice in this directory.

Use CPython 3.13.12 with SymPy 1.14.0. The program compares exact Bayes risk matrices, tests 54 small triple families, and checks a counterexample for directed loss.

```sh
python3 -B check_quadratic.py
```

Compare to expected.txt, including excess risk 8/3509 for the first indicator in the symmetric triple and directed optimal risk (25 − √369)/20. PosteriorRows.lean covers only the scalar restriction on the posterior rows, its two-root step, and binary row normalization. It was recompiled against the toolchain in lean-toolchain and the Mathlib pin in lakefile.toml. From a matching Mathlib environment run:

```sh
lake update
lake exe cache get
lake env lean PosteriorRows.lean
```

The output in lean-expected.txt gives the four printed axiom sets. The kernel check covers no structural matrix theorem. The triple and directed losses supply deliberate negative examples. No third-party libraries are redistributed.

The local Lean run used public Mathlib objects built with the proof-only Nat.Digits variant documented in the three-bit paper's formal/README.md. Its declaration and reported axiom set match the upstream theorem.
