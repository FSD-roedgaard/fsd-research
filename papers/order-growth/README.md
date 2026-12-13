# Order-invariant growth with prescribed macroscopic cones

[PDF](main.pdf) · [TeX](main.tex) · [AI contributions](../../AI-ASSISTANCE.md)

A fixed past-finite order can reproduce all fixed-size statistics of a supplied cone while height and width exponents vary. The construction takes the cone as an input.

## Verification scope

Written exhaustion and convergence proof. Finite conditional cylinder probabilities through five events are checked exactly for three laws. This result leaves open the question about a typical fixed infinite Poisson order.

## Reproduction

Run in this directory with CPython 3.13, assertions enabled. Saved text files next to the scripts show representative output. Compare integer conclusions and assertions. Timings and floating-point digits may vary.

~~~sh
python3 -B checks/tree.py
~~~
