# The storage rate for delayed parities of disjoint Boolean products

Read the [article](main.pdf) or compile [main.tex](main.tex) three times with pdfLaTeX and AMS packages. The bibliography is inline.

The [earlier paper](../storage-computation-capacity/main.pdf) obtained one interior contact and limiting information. The new paper resolves the general positive-density rate question under that same interface. It leaves the integer optimum for arbitrary finite lengths undetermined.

## Checks

From this directory run `python3 -B check.py` with Python 3.9 or later and no extra packages. Compare with [expected.txt](expected.txt). The tests compute full Walsh transforms on small formal cubes, then compare the pullback on the graph of the encoder against direct evaluation. They check 360 individual mask circuits, the moment inequalities at four integer exponents, and a sharp empty-bank family. The last test deliberately grants free program selection by the value of storage. It verifies all 512 record and query pairs in a model that violates the original inequality. These checks have finite scope.

For Lean 4.19.0 use the [proof instructions](proof/README.md). They include the precise endpoint names, a mutation, dependency traversal and the local Mathlib compiler issue. The circuit version of the real moment bound uses p = 2r. See the written proof for the broader sparsity formulation and for the additional corollaries. Internal checks do not establish an external priority or independent assessment.
