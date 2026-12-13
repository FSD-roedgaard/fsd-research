# Nine AND gates are necessary and sufficient for unrestricted Boolean multiplication in the field of order sixteen

[PDF](main.pdf) · [TeX](main.tex) · [AI contributions](../../AI-ASSISTANCE.md)

All four product bits together need nine binary ANDs with free affine operations and unrestricted reuse. Every affine hyperplane restriction needs eight.

## Verification scope

Computer-assisted proof. Both implementations exhaust the finite cases after the written reduction. The 19 local spaces and 990 final exclusions are reproducible. The implementations share mathematical assumptions. Neither is a formal proof.

## Reproduction

Run in this directory with CPython 3.13, assertions enabled. Use a C++17 compiler such as Apple Clang 21, without NDEBUG. The wrappers build temporary executables and compare transcripts automatically. Require the final comparison of the full local catalogues. Unix-like environment required.

~~~sh
python3 -B vector/replay.py
python3 -B fieldreview/review.py
~~~
