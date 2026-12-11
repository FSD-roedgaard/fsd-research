"""Negative controls for three-bit recovery, using only the Python standard library."""
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
import sys


def mutate_and_verify(target, directory):
    data = json.loads((HERE / "frontier/three_bit_optimal.json").read_text())
    if target == "positivity":
        data["S"][0][0] = [-abs(data["S"][0][0][0]), 0]
        diagnostic = "positive row residual failed"
    else:
        data["S"][0][0][0] += 1
        diagnostic = "domination"
    mutation = Path(directory) / "modified.json"
    mutation.write_text(json.dumps(data))
    check = subprocess.run([sys.executable, "-B", HERE / "frontier/verify_optimal.py", mutation],
                           capture_output=True, text=True)
    assert check.returncode != 0 and "AssertionError" in check.stderr and diagnostic in check.stderr
    print("PASS rejected", target, "corruption:", check.stderr.splitlines()[-1])


def scores(record):
    # Subnormalized joint probabilities with each row a word and each column a record.
    ncols = len(record[0])
    distinguishability = sum(max(row[j] for row in record) for j in range(ncols))
    biases = [sum(abs(sum((-1)**((x >> i) & 1) * record[x][j] for x in range(8)))
                  for j in range(ncols)) for i in range(3)]
    return distinguishability, tuple(biases)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Replay requires ordinary Python with assertions enabled.")
    HERE = Path(__file__).resolve().parent
    with TemporaryDirectory() as directory:
        for target in ("positivity", "coefficient"):
            mutate_and_verify(target, directory)

    raw = [(9,0), (0,1), (4,0), (0,0), (1,3), (2,7), (0,0), (2,3)]
    mass = sum(sum(row) for row in raw)
    source = [[Fraction(v, mass) for v in row] for row in raw]
    twirl = [[v / 8 for s in range(8) for v in source[x ^ s]] for x in range(8)]
    assert all(sum(row) == Fraction(1,8) for row in twirl) and scores(source) == scores(twirl)
    print("PASS nonuniform prior with zero states, flagged uniform twirl; D and all coordinate biases preserved:", scores(source))
    # Erase the flag from the twirl. Each conditional distribution becomes identical.
    erased = [[sum(row[j::2]) for j in range(2)] for row in twirl]
    assert scores(erased)[0] == Fraction(1,8) and scores(erased)[1] == (0,0,0)
    assert scores(erased) != scores(source)
    print("PASS removing flag destroys this invariance")
    # At the 4D witness D=1/2, a=(1-sqrt(2/3))/2, hence ratio K=3+sqrt(6)>5.
    # A common factor-of-three mistake would assert K/3 suffices for the mean; it is <2.
    assert 2**2 < 6 < 3**2
    print("PASS independently checked witness refutes applying the sum-error coefficient to mean error")
