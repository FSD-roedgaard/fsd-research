# Reproducing the finite checks

Exact thresholds, coupled records, arithmetic bounds, seeded synthetic checks and selected Lean statements. No hardware experiment.

Use Python 3.12 or 3.13 with assertions enabled in this directory. See [recorded output](expected.txt). Standard library Python. finite_test.py without arguments generates synthetic records. The optional singlet and product modes accept zero-based integer labels and a readout bit separated by whitespace, one pair per line. The guarantees assume independent uniform labels and the specified conditional mixtures.

Optional formal replay uses Lean 4.19.0 and matching Mathlib on LEAN_PATH. Add the current directory to that path, then run in order. This checks selected implications only. Generated .olean files are disposable.

~~~sh
export LEAN_PATH=".:$LEAN_PATH"
lean -DwarningAsError=true Flag.lean -o Flag.olean
lean -DwarningAsError=true Singlet.lean -o Singlet.olean
~~~


~~~sh
python3 -I -B budgets.py
python3 -I -B finite_test.py
python3 -I -B flags.py
~~~

See the [full argument](../main.pdf). All calculations and proof checks are author-side, with substantial generative AI assistance. No third-party validation is claimed.
