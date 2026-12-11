# Reproduction

Run in this directory with Python 3.13.12 and Lean 4.19.0. The four declarations concern five-coordinate examples and Hamming volumes. They do not encode an arbitrary oracle or the asymptotic bound.

```sh
lean --trust=0 FiniteParity.lean
python3 check.py
```

The .out.txt files and any axiom log record internal runs. mutation.txt specifies a deliberately false variant. The finite tests do not establish the unrestricted mathematical result.
