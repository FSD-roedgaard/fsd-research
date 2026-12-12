# Recovering a word when individual tests know the true prefix

R. B. Rødgaard, Foundational Scientific Discovery, Nuuk, Greenland

[Paper](main.pdf) · [LaTeX source](main.tex) · [Internal replay](replay.txt)

Each local decoder knows the true earlier bits and acts on an intact copy in its own decision problem. The whole-string decoder receives one copy and no prefix. This difference in information matters. The general lower bound uses noncommuting terminal matrices in the dual representation. The commuting case has a separate sharp upper envelope. The exact general supremum is unknown.

## Reproduction

Compile main.tex at least twice with pdfLaTeX and the AMS classes. From this folder, run the scalar checks with the Python standard library and assertions enabled. The matrix check is optional and requires external NumPy. The internal run used CPython 3.13.12 and NumPy 2.2.6. Installation is unnecessary in a matching environment.

```sh
python3 -B replay.py
python3 -m pip install -r requirements.txt
python3 -B replay.py --matrix
```

The first four lines of replay.txt correspond to the scalar run. Rational upper and lower enclosures verify the simplex separation, the finite spectral schedule and the numerical enclosure of the limiting constant. A transfer exceeding the donor's eigenvalue must be rejected. The large finite example evaluates the analytic spectral formulas without constructing its enormous physical tree.

The remaining checks are numerical. They compare simplex errors with direct eigendecompositions, detect noncommuting terminal matrices and compare a three-split tree with an explicit physical experiment, including the optimal word score and the conditional errors in reverse order. They support the calculation but cannot establish the general martingale representation or the limit.

## Optional scalar proof

With Lean 4.19.0 and the compiled Mathlib 4.19.0 dependencies available on LEAN_PATH, run the following command.

```sh
lean -DwarningAsError=true formal/Simplex.lean
```

The expected [axiom inventory](formal/axioms.txt) is supplied. The declaration assumes three nonnegative square roots of 60, 41 and 24 in a linearly ordered field and proves their sum exceeds 19. It checks only that scalar step of the four-bit example. The quantum argument and the remaining inequalities are written proofs.

Alternatively use the pinned Lake project to obtain external dependencies. The internal run used precompiled imports directly and did not test this network installation path.

```sh
cd formal
lake update
lake exe cache get
lake env lean -DwarningAsError=true Simplex.lean
```

The manuscript and checking code share AI-assisted provenance. These checks are internal and no independent validation is claimed.
