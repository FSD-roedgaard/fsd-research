# Sharp trace distance and Bures angle bounds for inconsistent quantum transcripts

R. B. Rødgaard, Foundational Scientific Discovery, Nuuk, Greenland

The question is how much the final record of a finite quantum interaction may have to change when a sum of local trace errors is bounded. Earlier records may change freely. Theorem 2.2 treats compatible hierarchies of nested constraints, Corollary 2.3 treats a prescribed quantum comb and the choice of one order, and Theorems 3.1 and 3.2 treat arbitrary channel transitions. The two regimes have different sharp trace-distance bounds. The extremal claims are suprema over the indicated models. The paper gives no general resource guarantee for efficient computation, memory-limited implementations or hidden environments.

## Replay

Use CPython 3.12.16 with assertions enabled and Lean 4.19.0 with its standard library. No third-party Python package, Mathlib installation, paid software or external data are required. Preinstall these runtimes before offline use. From this directory run

    python3 -I -B replay.py

Set the LEAN environment variable to the path of a local Lean executable if needed. For a separate computational check use the option --python-only. It explicitly skips all formal checks. The script compares outputs to the included reference records, with line endings normalized. The expected full output is in replay.txt.

The two exact computations exercise a noncommuting lift, two nested prefixes, a violated marginal for a naive lifting rule, finite Bell witnesses, a four-record gap of 1677001/3577920 at total error 1/6, and 66 qutrit profiles with 1,661 records. A mutation control changes the numerator by one and must trigger the certificate assertion.

## Scope

All 65 Lean declarations use explicit premises and the standard library. The files expose their logical dependencies via #print axioms.

- Completion.lean treats positive kernels on pointed spaces. It checks a conditional replacement inequality, propagation and completion of guides under explicit kernel assumptions. Identifying the kernels with complex quadratic forms is a written step.
- Nesting.lean checks statements on nested projections, dilation and the loss sum assuming the stated inner product identities, ranges and local budgets.
- Spectral.lean checks the weighted equal-trace scalar estimate for lists assuming the eigenrow inequalities. The auxiliary construction and the unequal-mass scaling are in the paper.

These components support Section 2. The channel duality, qutrit sharpness arguments, existence of the filters and the complete distance theorems are written mathematics. All replays are internal. External priority and independent mathematical validation remain open. The manuscript describes the use of generative AI for proofs, literature comparison, code, verification and writing.

## Typesetting

Use a standard AMS LaTeX installation with amsart, amsmath, amssymb and amsthm. Run pdflatex -halt-on-error main.tex three times in a working copy. The four editable TeX files include the bibliography. The supplied PDF was rendered with a local JavaScript build of pdfTeX. Fonts and engine metadata may differ on a native build.
