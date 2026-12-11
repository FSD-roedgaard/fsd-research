# Reproduction

Run `python3 -I check.py` from this directory. The check uses exact rational arithmetic in the Python standard library. The recorded interpreter was CPython 3.9.6. Compare stdout with `expected.txt`. An assertion failure returns a nonzero status. Use the default assertion setting.

These small finite cases exercise the identities described in the manuscript. They do not prove its quantified theorems.
