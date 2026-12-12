# Recovering a word from incompatible bit tests and a variance inequality on the cube

See [the paper](main.pdf) and [editable AMS source](main.tex). Run pdfLaTeX three times. All bibliography entries are included.

The proof is analytic and independent of the four-bit certificate. The construction at word error one half is known. For nearly readable records the relevant distinction is whether a correction survives adding a perfectly readable sector. The estimate for the vector of errors is homogeneous. The finite factor 900 need not be optimal. The asymptotic result does not supply an exact formula at arbitrary finite lengths.

## Ordered trace identities

Run `python3 -B check_trace.py` from this directory with Python 3.9 or later. Compare with [expected.txt](expected.txt). Twenty trace and polynomial identities must pass. A concrete negative control gives squared norms 1 and 0 when a factor is moved across a product. The check depends only on the Python standard library. The identities support the written proof. They do not check positivity, averaging, asymptotic uniformity or the reduction from physical measurements.

## Scalar Lean checks

With Lean 4.19.0 and matching compiled Mathlib imports in LEAN_PATH run `lean -DwarningAsError=true Gap.lean`. Alternatively use a disposable copy with Lake and Git, run `lake update`, `lake exe cache get`, then `lake env lean -DwarningAsError=true Gap.lean`. The latter route requires upstream access and has not been tested here. The former was checked locally. The release includes [dependency details](../../reproduction/lean/README.md). Compare the output with [the axiom inventory](axioms.txt).

The declarations aggregate, fair and vector have hypotheses on scalar quantities such as the second moments or weighted cancellation estimate. Their conclusions give the numerical constants for the corresponding finite estimates. No formal verification of the covariance representation, matrix product estimates or limiting theorem is claimed. Internal replay shares the project's AI-assisted provenance.
