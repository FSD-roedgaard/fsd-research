# Reproduction

Run in this directory with Python 3.13.12 and Lean 4.19.0. The Lean certificate is limited to seven points. The Python test enumerates all fixed seven-query sets on 15 points; the adaptive number in its output is evaluated from the proved formula.

```sh
lean --trust=0 SteinerTriples.lean
python3 check.py
```

The .out.txt files and any axiom log record internal runs. mutation.txt specifies a deliberately false variant. The finite tests do not establish the unrestricted mathematical result.
