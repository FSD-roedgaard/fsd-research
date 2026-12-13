# The exact cost of applying a preprocessed matrix to a new vector

[PDF](main.pdf) · [TeX](main.tex) · [AI contributions](../../AI-ASSISTANCE.md)

With a fixed online program and free matrix-only preprocessing, the exact multiplication cost is max(m, ceil(n(m+1)/2)). The historical comparison with Winograd remains incomplete.

## Verification scope

Lean checks the binary translation bound and matching even-width binary construction. Controls cover finite fields and small Fourier comparisons. Other fields, odd widths, approximation and redundancy use written arguments.

## Reproduction

Run in this directory with CPython 3.13, assertions enabled. Saved text files next to the scripts show representative output. Compare integer conclusions and assertions. Timings and floating-point digits may vary.

Use Lean 4.19.0. See [dependency and scope notes](../../reproduction/lean/README.md). Run the shared focused.py command documented there to resolve imports between papers.

~~~sh
python3 -B checks/controls.py
python3 -B checks/verify_matrix.py
~~~
