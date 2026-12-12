# Local limits for random walks selected by agreement under conjugation

[Read the paper](main.pdf) · [LaTeX with bibliography](main.tex)

Theorem 1.1 treats a finitely generated group and independent descriptions using random conjugations. At least four descriptions suffice for a late-interval local limit. The remaining motion can have rank zero. With persistent reference paths the theorem covers averaged laws and conditional laws for almost every collection of paths. The counterexamples with two or three descriptions concern the averaged laws with fresh references or persistent left updates.

## Reproduction

Run in this directory using CPython 3.9 or later with assertions enabled. Only the standard library is required. The reference run used CPython 3.9.6.

```sh
python3 -I -B tests/frames.py > observed.txt
diff -u tests/expected.txt observed.txt
```

The script checks finite identities and examines 19,531 words of lengths zero through six. It bounds the fixed-step reflection example through 1,024 steps at selected sizes. The four-letter example gives 4 words for each unit central displacement and 28 neutral words, with retained variance rate 1/8,388,608.

For the nine finite Lean statements, use Lean 4.19.0 with its standard library. The toolchain file selects that version with elan. No Mathlib installation is required.

```sh
cd formal
lean --version
lean -DwarningAsError=true Frames.lean > observed.txt
diff -u expected.txt observed.txt
cd ..
```

The comparisons should print no differences. The expected Lean transcript lists each declaration's axiom dependencies. To rebuild the manuscript, use pdfLaTeX with standard AMS packages and fonts. Repeat once more if references change.

```sh
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

The PDF used AMS article class 2.20.2. Different TeX installations can change line breaks, metadata and file digests.

## Scope

The formal source proves finite word rearrangements, support properties and counting inequalities. The fixed-step calculations do not check the continuous-time limits. The probabilistic proofs, almost-sure quantifiers, local limit and sharpness constructions are written mathematics without proof-assistant certification or independent academic validation.
