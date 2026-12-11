# Simultaneous decoding bounds for finite-valued quantum readouts

Use ordinary Python with assertions enabled. Run commands from the paper directory. All tests are internal reproductions. The PDF is built from main.tex and its included TeX sources. From a standard TeX installation run pdflatex twice in this directory.

Use CPython 3.13.12 and NumPy 2.2.6. Witnesses contain integer arrays, read in uncompressed JSON order. The primary verifier checks exact relative normalization bounds and the second uses independent group multiplication and CRT reconstruction.

```sh
cd evidence
python3 -B verify_transport.py four_bit_sos.json.gz
python3 -B verify_transport.py two_ternary.json.gz
python3 -B verify_transport.py two_quaternary.json.gz
python3 -B independent_coefficients.py
python3 -B negative_control.py
```

Expected outputs are in evidence/expected.txt. The upper bounds per **sum** are 191501/100000, 1741/1000, and 1851/1000 respectively. Multiplying by the number of questions converts each to a bound per mean error. Each upper bound leaves a gap above the displayed lower example.

RelativeRepair.lean contains supporting word-telescoping and scalar normalization lemmas. A fresh run is recorded in lean-expected.txt. From this paper's directory, in an environment with Lean 4.19.0:

```sh
lake update
lake exe cache get
lake env lean RelativeRepair.lean
```

Neither the wordwise result nor its numerical constants have been checked end to end in Lean. Their proof uses the written correction lemma and the supplied finite integer calculations. Third-party compilers and dependencies are retrieved separately.

For the transport comparison run python3 -B evidence/real_sign_certificate.py and python3 -B evidence/quaternion_controls.py. The latter requires SymPy 1.14.0. Compare with evidence/transport-expected.txt. The real-sign script checks all 32 gauges, and the mixed quaternionic control has an exactly nonzero loop commutator.

The local Lean run used public Mathlib objects built with the proof-only Nat.Digits variant documented in the three-bit paper's formal/README.md. Its declaration and reported axiom set match the upstream theorem.
