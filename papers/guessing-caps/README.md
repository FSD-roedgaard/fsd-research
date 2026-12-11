# Coordinate sections and boundary reduction for quantum guessing probabilities

Use ordinary Python with assertions enabled. Run commands from the paper directory. All tests are internal reproductions. The PDF is built from main.tex and its included TeX sources. From a standard TeX installation run pdflatex twice in this directory.

Use CPython 3.9.6 standard library for the quarter-section examples, and CPython 3.13.12, SymPy 1.14.0 and z3-solver 4.16.0.0 for the isolated algebraic endpoint. The exact verification uses polynomial remainders, a rational count of roots in the isolating interval, and QF_NRA unsatisfiability over the reals.

```sh
python3 -B quarter_check.py
python3 -B three_word_algebra.py
```

Expected outputs appear in expected.txt and punctured-expected.txt. The two-bit affine necessity and attainable segments have a focused Lean project (formal/README.md). The all-dimension coordinate sections, subgroup representation, normalized error face, and punctured-square operational reduction use the written arguments in the paper. Finite checks alone do not establish them.

Run python3 -B negative_control.py to reproduce the deliberate altered-formula test in negative-expected.txt.
