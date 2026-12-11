# Exact finite controls

Run `python3 -B levels.py` with Python 3.10 or newer and compare its 20 rows to levels.expected.txt. Each row gives the level type, cardinality, vanishing polar count, hard-mask count, surviving candidate count and hard masks. The surviving-candidate count must always be zero.

Run the additional mutation as `python3 -B negative.py`. The script uses a temporary directory and exits with failure if the altered prediction survives. Baseline runs used Python 3.13.12 and the platform C++17 compiler where needed.
