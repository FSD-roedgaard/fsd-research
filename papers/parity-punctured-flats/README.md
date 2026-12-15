# Parity restrictions and the exponent of punctured binary flats

R. B. Rødgaard · [ORCID](https://orcid.org/0009-0007-6509-2208) · Independent Researcher, Foundational Scientific Discovery, Nuuk, Greenland

[Read the paper](main.pdf) · [LaTeX](main.tex) · [Expected output](checks/expected.txt)

Parity restriction separates one-bit and unrestricted thresholds for d ≥ 3. For binary three-flats the unrestricted exponent lies in [5/13, 0.42729736).

Analytic scalar separation. The numerical endpoint uses two integer certificate implementations. Each result is a preprint. OpenAI ChatGPT and Codex assisted extensively with mathematical exploration, central arguments and proofs, computation, code, literature review, checks and drafting. Rico Brinch Rødgaard directed the research and set objectives, constraints and verification standards. No independent human validation is claimed.

## Reproduction

For the paper run pdfLaTeX on main.tex three times from this directory. The bibliography and formatting are embedded. For the calculations change into checks and run these commands with assertions enabled. The recorded environment used CPython 3.13.12 with the standard library. Compare the conclusions and exact integers. Floating-point residuals can vary.

~~~sh
python3 -B counts.py
python3 -B parity_cert.py
python3 -B ordered_audit.py
~~~
