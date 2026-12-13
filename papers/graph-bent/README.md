# Exact multiplicative complexity of explicit cubic bent functions

[PDF](main.pdf) · [TeX](main.tex) · [AI contributions](../../AI-ASSISTANCE.md)

A graph with q vertices and s edges gives a bent function on 2(q+s) inputs with exact cost q+2s binary AND gates.

## Verification scope

The graph result, including the complete graph specialization, is formalized in Full.lean and its dependencies. The other families and extensions require the written arguments. Truth tables, elimination and small synthesis supply separate checks.

## Reproduction

Run in this directory with CPython 3.13, assertions enabled. Use a C++17 compiler such as Apple Clang 21, without NDEBUG. Saved text files next to the scripts show representative output. Compare integer conclusions and assertions. Timings and floating-point digits may vary.

Use Lean 4.19.0. See [dependency and scope notes](../../reproduction/lean/README.md). Run the shared focused.py command documented there to resolve imports between papers.

~~~sh
python3 -B checks/check.py
python3 -B checks/constant_gap.py
work=$(mktemp -d)
c++ -O3 -std=c++17 checks/synthesis.cpp -o "$work/synthesis"
"$work/synthesis" > "$work/result.json"
cmp checks/synthesis.json "$work/result.json"
~~~
