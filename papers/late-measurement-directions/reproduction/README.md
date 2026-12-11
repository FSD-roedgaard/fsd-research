# Reproduction

Run in this directory with Python 3.13.12 and Lean 4.19.0. Only the scalar ellipse and tangent identities and bound are in Lean. For the kernel check first run `lake update` and `lake exe cache get` with the pinned tooling. The internal run reused the matching upstream object closure; its build included an alternate proof in an imported arithmetic dependency. See the portfolio verification notes.

Install the versions in requirements.txt in an isolated environment.

```sh
lake env lean --trust=0 CliffordScalar.lean
python3 check.py
```

The .out.txt files and any axiom log record internal runs. mutation.txt specifies a deliberately false variant. The finite tests do not establish the unrestricted mathematical result.
