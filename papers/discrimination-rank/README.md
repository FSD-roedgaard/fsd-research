# Rank excess and stability of minimum-error quantum measurements

Use ordinary Python with assertions enabled. Run commands from the paper directory. All tests are internal reproductions. The PDF is built from main.tex and its included TeX sources. From a standard TeX installation run pdflatex twice in this directory.

The exact examples use CPython 3.13.12 and SymPy 1.14.0. The first script covers a noncommuting dual and 92 integer budget examples. The other two check relative-margin and synthesis localization calculations, including counterexamples to stronger intermediate claims. Compare to expected.txt, relative-expected.txt and localization-expected.txt.

```sh
python3 -B rank_budget.py
python3 -B check_relative.py
python3 -B check_localization.py
```

The independently runnable Lean subproject checks the physical projectivity threshold, slack, stability, uniqueness and a sharpness example. The general full-spectrum budget, common-decoder relative bound and tracial application also use written arguments. See formal/README.md.

Run python3 -B negative_control.py to reproduce the deliberate altered-formula test in negative-expected.txt.
