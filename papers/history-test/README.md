# The entropy cost of interval-shaped pasts in random causal orders

[PDF](main.pdf) · [TeX](main.tex) · [AI contributions](../../AI-ASSISTANCE.md)

Uniform birth lists have a sharp conditional cost for frequent near-full pasts. Under order-invariant growth, mean total variation distance from fresh interval samples tends to one.

## Verification scope

Written geometric, concentration and asymptotic arguments. Lean verifies a finite reverse branching bound under cap assumptions. Exact checks cover 5,231 naturally labelled orders through six events and small square samples. The average conclusion permits exceptional sizes.

## Reproduction

Run in this directory with CPython 3.13, assertions enabled. Saved text files next to the scripts show representative output. Compare integer conclusions and assertions. Timings and floating-point digits may vary.

Use Lean 4.19.0. See [dependency and scope notes](../../reproduction/lean/README.md). 

~~~sh
python3 -B checks/backward.py
python3 -B checks/intervals.py
lean lean/Backward.lean
~~~
