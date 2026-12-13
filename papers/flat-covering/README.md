# Smaller sets for punctured binary flats via common linear checks

[PDF](main.pdf) · [TeX](main.tex) · [AI contributions](../../AI-ASSISTANCE.md)

The unrestricted binary three-flat exponent is below 0.42729823688903. An entropy infimum over all block lengths characterizes the exponent. The exact numerical value stays open.

## Verification scope

The type, rank, completion and limit arguments are written proofs. Lean checks the finite covering inequalities under their stated hypotheses, selection, elementary integer comparisons and dual examples. The explicit ratio and finite dimension are bounded with rational arithmetic. The floating-point search is exploratory.

## Reproduction

Run in this directory with CPython 3.13, assertions enabled. The numerical environment used NumPy 2.2.6, SciPy 1.15.3 and SymPy 1.14.0. Saved text files next to the scripts show representative output. Compare integer conclusions and assertions. Timings and floating-point digits may vary.

Use Lean 4.19.0. See [dependency and scope notes](../../reproduction/lean/README.md). Export MATHLIB_DIR pointing at a built Mathlib 4.19.0 checkout. Run the shell wrapper with lean on PATH.

~~~sh
python3 -B checks/kernel_check.py
python3 -B checks/rate_audit.py
python3 -B checks/finite.py
python3 -B checks/finite_audit.py
python3 -B checks/tune.py
sh lean/replay.sh
lean lean/Dual.lean
~~~
