# Boolean recovery from separately optimized quantum bit tests

[PDF](main.pdf) · [TeX](main.tex) · [AI contributions](../../AI-ASSISTANCE.md)

A sharp coefficient of 1 + sqrt(1 - 1/k) controls any Boolean decision on k bits. With positive error only parity and its complement attain it.

## Verification scope

The operator inequality, reducing subspaces, attaining measurement and equality classification are written proofs. Lean checks two scalar steps. Exact signed-incidence and sign mutation tests cover lengths two through eight. Other tests include numerical ensembles.

## Reproduction

Run in this directory with CPython 3.13, assertions enabled. The numerical environment used NumPy 2.2.6, SciPy 1.15.3 and SymPy 1.14.0. Saved text files next to the scripts show representative output. Compare integer conclusions and assertions. Timings and floating-point digits may vary.

Use Lean 4.19.0. See [dependency and scope notes](../../reproduction/lean/README.md). Run the shared focused.py command documented there to resolve imports between papers.

~~~sh
python3 -B checks/boolean_checks.py
python3 -B checks/equality.py
~~~
