# Sharp dimension-independent bounds for three-bit quantum recovery

Use ordinary Python with assertions enabled. Run commands from the paper directory. All tests are internal reproductions. The PDF is built from main.tex and its included TeX sources. From a standard TeX installation run pdflatex twice in this directory.

## Exact fair and unequal-weight evidence

The fair checkers use the Python standard library only (tested with 3.9.6). The second verifier uses a different Gram and polynomial calculation on the same three JSON witnesses. At degree ten there are 3,070 reduced words per line. Successful outputs and the rejection of a one-unit coefficient error and a negative Gram diagonal are recorded in evidence/fair-replay.txt.

```sh
cd evidence
python3 -B frontier/verify_optimal.py frontier/three_bit_optimal.json
python3 -B frontier/verify_optimal.py frontier/three_bit_chord_low.json
python3 -B frontier/verify_optimal.py frontier/three_bit_chord_high.json
python3 -B algebraic_audit.py frontier/three_bit_optimal.json frontier/three_bit_chord_low.json frontier/three_bit_chord_high.json
python3 -B frontier/check_attainment.py
python3 -B adversarial_controls.py
```

For the unequal-weight theorem use CPython 3.12.16, NumPy 2.3.5 and a C99 compiler (CC selects the compiler). The replay operates on the same finite integer data; no optimizer is required. Expected constraint ranks are 19 and 5, coefficient rank 1,840 and compatibility rank 7 in 1,847 dimensions. See evidence/weighted-replay.txt.

```sh
python3 -B transport/check_face_membership.py
python3 -B frontier/verify_weight_neighborhood.py --integer
python3 -B transport/exact_dot.py
```

The formal project covers the universal fair least coefficient, with separate mean-error and sum-error statements. The polygon uses additional written and arithmetic arguments. The unequal-weight proof is analytic with finite rank inputs. It gives no numerical radius. See formal/README.md.

With SymPy 1.14.0, the qubit comparison is replayed by running python3 -B evidence/three_bit_qubit.py. See evidence/qubit-expected.txt.
