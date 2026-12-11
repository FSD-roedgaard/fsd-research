# Exact finite controls

From this directory run `python3 -B replay.py` with Python 3.9 or newer and a C++17 compiler on PATH. The script checks the expected output files and rejects a strict finite-moment guard and a corrupted polynomial norm. The finite circuit and period cases, sparse and discrete-polynomial tests supplement the written and Lean proofs. The 3.9-compatible population count was used for this run.

For the quadratic-pencil example, run `python3 -B pencils.py` with Python 3.10 or newer and compare to pencils.expected.json. The expected example is Z=11/8, a=4/11. This is a bounded exact check of the general written extension.
