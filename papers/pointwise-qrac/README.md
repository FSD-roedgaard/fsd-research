# A counterexample to the pointwise decoding conjecture for quantum random access codes

R. B. Rødgaard · [ORCID](https://orcid.org/0009-0007-6509-2208) · Independent Researcher, Foundational Scientific Discovery, Nuuk, Greenland

[Read the paper](main.pdf) · [LaTeX](main.tex) · [Expected output](checks/expected.txt)

A five-bit, four-qubit code refutes the pointwise guarantee in Conjecture 1 of Lin and de Wolf (arXiv:2506.01903v1). Their averaged results are unaffected.

Written proof, exact five-bit arithmetic, mutation tests and an independent matrix implementation. Each result is a preprint. OpenAI ChatGPT and Codex assisted extensively with mathematical exploration, central arguments and proofs, computation, code, literature review, checks and drafting. Rico Brinch Rødgaard directed the research and set objectives, constraints and verification standards. No independent human validation is claimed.

## Reproduction

For the paper run pdfLaTeX on main.tex three times from this directory. The bibliography and formatting are embedded. For the calculations change into checks and run these commands with assertions enabled. The recorded environment used CPython 3.13.12, NumPy 2.2.6. Compare the conclusions and exact integers. Floating-point residuals can vary.

~~~sh
python3 -B qrac_exact.py
python3 -B Controls.py
python3 -B full_matrix.py
~~~
