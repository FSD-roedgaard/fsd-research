# The multiplicative complexity of symmetric quartic Boolean functions and truncated Hamming weight

[PDF](main.pdf) · [TeX](main.tex) · [AI contributions](../../AI-ASSISTANCE.md)

The exact AND count for a symmetric quartic differs from the usual two carry levels by at most one. The lowest bits of Hamming weight attain the column-compression bound.

## Verification scope

Lean verifies the first-gate implication conditional on the signed-sum hypothesis. Establishing that hypothesis, the remaining residues and the truncated-weight law are written proofs. The script checks spectra through 128 and quartic circuits through 14 inputs.

## Reproduction

Run in this directory with CPython 3.13, assertions enabled. Saved text files next to the scripts show representative output. Compare integer conclusions and assertions. Timings and floating-point digits may vary.

Use Lean 4.19.0. See [dependency and scope notes](../../reproduction/lean/README.md). Run the shared focused.py command documented there to resolve imports between papers.

~~~sh
python3 -B checks/symmetric.py
~~~
