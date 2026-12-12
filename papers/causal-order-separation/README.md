# The first distinguishing causal order in a smooth family of spacetimes

[Read the paper](main.pdf) · [LaTeX and bibliography](main.tex)

Theorem 2.1 separates two questions. Any two distinct members of one smooth, compact family can be distinguished by an order experiment of some finite size. No single size distinguishes every pair. The claim addresses a smooth interpretation of conjecture (ii) in section III of Bombelli's revised preprint. It has no implication for a class required to solve particular matter equations. The metrics are analytic in spacetime. Dependence on the parameter is smooth and fails to be analytic at zero.

## Exact finite checks

Use Python 3.9 or later, standard library only. Run from this directory.

```sh
python3 -I -B tests/alias_certificate.py > observed.json
diff -u tests/expected.json observed.json
```

The script counts signed frequency words by integer convolution and checks the leaf bound with rational arithmetic. It covers 620 pairs of an even sample threshold from 2 through 40 and a spatial dimension from 2 through 32. For threshold 2 in spatial dimension 2, the first odd return occurs at length 3 with multiplicity 6. The maximum relative leaf bound is 2/5. The general proof is in the paper.

## Supporting formal lemmas

Use Lean 4.19.0 and the included standard library. The toolchain identifier is recorded in formal/lean-toolchain. No Mathlib installation is required. With this toolchain already installed, run

```sh
cd formal
lean --version
lean -DwarningAsError=true Resonance.lean > observed.txt
diff -u expected.txt observed.txt
cd ..
```

The three declarations in namespace Resonance concern the integer balance of frequencies. The first lower-bounds odd degree, the second classifies equality at even frequency and the third verifies the first possible odd degree. Their printed axiom dependencies are recorded in expected.txt. The claims about integration, geometric regularity, the full chronology law and stability are written proofs without end-to-end formal verification or independent academic validation.

## Typesetting

Use pdfLaTeX with standard AMS classes and fonts. The release used a pdfTeX engine and AMS article class 2.20.2. Run again if the engine requests another pass. TeX versions can affect metadata, pagination and the output digest.

```sh
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```
