# Boolean recovery from separately optimized quantum bit tests

R. B. Rødgaard · [ORCID](https://orcid.org/0009-0007-6509-2208) · Independent Researcher, Foundational Scientific Discovery, Nuuk, Greenland

[Read the paper](main.pdf) · [LaTeX](main.tex) · [Expected output](checks/expected.txt)

The inequality applies to k ≥ 1. The equality classification assumes k ≥ 2 and positive function error. The zero-trace case precedes normalization.

Written equality proof, signed bases and a one-bit counterexample. Each result is a preprint. OpenAI ChatGPT and Codex assisted extensively with mathematical exploration, central arguments and proofs, computation, code, literature review, checks and drafting. Rico Brinch Rødgaard directed the research and set objectives, constraints and verification standards. No independent human validation is claimed.

## Reproduction

For the paper run pdfLaTeX on main.tex three times from this directory. The bibliography and formatting are embedded. For the calculations change into checks and run these commands with assertions enabled. The recorded environment used CPython 3.13.12, NumPy 2.2.6 and SymPy 1.14.0. Compare the conclusions and exact integers. Floating-point residuals can vary.

~~~sh
python3 -B boolean_checks.py
python3 -B equality.py
python3 -B boundary.py
~~~

## Earlier checks

The [correction notice](CORRECTION.md) identifies the changes from v1.3.0. The original two .txt outputs, style.tex and Lean files are retained for comparison. The revised source is self-contained. Lean covers two scalar steps only. See the [dependency notes](../../reproduction/lean/README.md).
