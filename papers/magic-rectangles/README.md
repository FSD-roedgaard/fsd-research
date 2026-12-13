# Robust self-testing and optimal moments for two-row magic rectangles

[PDF](main.pdf) · [TeX](main.tex) · [AI contributions](../../AI-ASSISTANCE.md)

The proposed error bound for the two-row game is of order n^(9/2) times the square root of the score deficit. Optimal first-level moments with cross terms are unique only for two or three columns.

## Verification scope

Written operator and transport arguments, including the cyclic commuting assertion. Exact small moment controls through five columns and numerical stability checks. The uniform-input random access code conclusion averages state errors and controls all tests after one identification. No formal operator proof.

## Reproduction

Run in this directory with CPython 3.13, assertions enabled. The numerical environment used NumPy 2.2.6, SciPy 1.15.3 and SymPy 1.14.0. Saved text files next to the scripts show representative output. Compare integer conclusions and assertions. Timings and floating-point digits may vary.

~~~sh
python3 -B checks/moment_checks.py
python3 -B checks/rectangle_checks.py
~~~
