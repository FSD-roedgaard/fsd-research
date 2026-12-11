# Exact finite controls

Run `python3 -B check.py` with Python 3.10 or newer. Compare the printed JSON to expected.json. The computation checks all four-dimensional banks of linear masks on seven coordinates, Fourier coefficients, and the displayed scheduling identities; extensions to all nonlinear banks use the proof.

Run the additional mutation as `python3 -B negative.py`. The script uses a temporary directory and exits with failure if the altered prediction survives. Baseline runs used Python 3.13.12 and the platform C++17 compiler where needed.
