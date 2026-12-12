# Euclidean rigidity from reunion probabilities for symmetric Markov semigroups

[Read the paper](main.pdf) · [LaTeX with bibliography](main.tex)

Theorem 1.1 starts from symmetric stochastic semigroups on finite or countable sets. A transitive symmetry group, nontrivial bounded return growth and a normalized coincidence test over a prescribed set of scales force the clock ratio to equal two. The inferred local limit along suitable subsequences is Euclidean. A convergent reference ratio fixes one dimension. Proposition A.1 treats a single geometric progression. Theorem B.1 substitutes common diagonal returns and a shared random starting state for transitivity.

## Reproduction

Run these commands in this directory using Python 3.9 or later with assertions enabled. Only the standard library is required.

```sh
python3 -I -B tests/dimselect.py > observed.txt
diff -u tests/expected.txt observed.txt
```

The reference was reproduced with CPython 3.9.6. The rational integral in equation (5.1) gives exactly 1/72. The planar example at scale 128 gives approximately 1.28 × 10⁻⁷. Its deliberately mismatched clock gives about 0.0238. The jump example gives about 0.01389 despite a similar return ratio. The script also checks the two graph identities in Appendix B. Last digits of floating-point results may vary across platforms. The script checks tolerances and exact finite identities internally.

Build the paper with pdfLaTeX and the standard AMS classes and fonts. Run twice more if the engine requests a repeat for references.

```sh
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

The release PDF used the pdfTeX engine with AMS article class 2.20.2. Layout, metadata and binary digests can vary with the TeX distribution.

## Scope

The tests illustrate examples and check selected identities. The continuum reasoning is a written proof without proof-assistant verification or independent academic validation. The test has strong multiscale hypotheses and supplies no effective sample-size bound for general reconstruction. The result concerns the geometry inferred from the specified transition law.
