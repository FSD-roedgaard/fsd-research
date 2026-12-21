# Reproducing the finite checks

Exact sampling, radical enclosures, finite matrix controls and conditional Lean lemmas. The operator proof is analytic.

Use Python 3.12 or 3.13 with assertions enabled in this directory. See [recorded output](expected.txt). Use SymPy 1.14 for restriction.py. Other Python files use the standard library. The interval check uses integer endpoints at scale 10^42 with coarser outward printing. Finite checks do not imply a general inequality.

Optional formal replay uses Lean 4.19.0 and matching Mathlib on LEAN_PATH. Add the current directory to that path, then run in order. This checks selected implications only. Generated .olean files are disposable.

~~~sh
export LEAN_PATH=".:$LEAN_PATH"
lean -DwarningAsError=true Adjacent.lean -o Adjacent.olean
lean -DwarningAsError=true Trace.lean -o Trace.olean
lean -DwarningAsError=true Transfer.lean -o Transfer.olean
lean -DwarningAsError=true Assemble.lean -o Assemble.olean
~~~


~~~sh
python3 -I -B controls.py
python3 -I -B intervals.py
python3 -I -B restriction.py
~~~

See the [full argument](../main.pdf). All calculations and proof checks are author-side, with substantial generative AI assistance. No third-party validation is claimed.
