# Partition errors and asymmetric Bayes loss near orthogonal quantum records

Use ordinary Python with assertions enabled. Run commands from the paper directory. All tests are internal reproductions. The PDF is built from main.tex and its included TeX sources. From a standard TeX installation run pdflatex twice in this directory.

Use CPython 3.13.12 with the versions in requirements.txt. From the paper directory run:

```sh
python3 -B check_local.py
```

The symbolic minimization and real-algebra comparison are exact. Numerical seeded matrix and small-t tests illustrate the finite inequalities and tangent construction. Compare to expected.txt; rounding in the latter calculations is platform-dependent. The arbitrary-POVM infimum, sharp tangent formula and physical rank-profile descent are written arguments. Small matrix examples do not formally verify these limits.

Run python3 -B negative_control.py to reproduce the deliberate altered-formula test in negative-expected.txt.
