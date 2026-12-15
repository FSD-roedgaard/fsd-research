# Quantum recovery from separating binary questions

R. B. Rødgaard · [ORCID](https://orcid.org/0009-0007-6509-2208) · Independent Researcher, Foundational Scientific Discovery, Nuuk, Greenland

[Read the paper](main.pdf) · [LaTeX](main.tex) · [Expected output](checks/expected.txt)

Separating binary questions give a bound on identification error. The sharp multiplier on mean bit error on the full cube is n + √(n(n−1)).

Written operator proof, finite cube tests, numerical checks and exact scalar identities. Each result is a preprint. OpenAI ChatGPT and Codex assisted extensively with mathematical exploration, central arguments and proofs, computation, code, literature review, checks and drafting. Rico Brinch Rødgaard directed the research and set objectives, constraints and verification standards. No independent human validation is claimed.

## Reproduction

For the paper run pdfLaTeX on main.tex three times from this directory. The bibliography and formatting are embedded. For the calculations change into checks and run these commands with assertions enabled. The recorded environment used CPython 3.13.12, NumPy 2.2.6 and SymPy 1.14.0. Compare the conclusions and exact integers. Floating-point residuals can vary.

~~~sh
python3 -B cube_exact.py
python3 -B separating_verify.py
python3 -B coefficients.py
~~~
