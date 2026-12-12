"""Verify a normal run, then reject a wrong formula on the same inputs."""
from pathlib import Path
import subprocess
import sys

base = Path(__file__).resolve().parent
source = (base / "check.py").read_text(encoding="utf-8")
expected = (base / "expected.txt").read_text(encoding="utf-8")
normal = subprocess.run([sys.executable, "-"], check=True, input=source,
                        text=True, capture_output=True)
if normal.stdout != expected:
    raise RuntimeError("Finite checks differ from expected.txt")
# Count only jumps landing exactly on a cut, omitting overshoots.
token = "sum(q[l][:i+1])"
if source.count(token) != 1:
    raise RuntimeError("Cannot identify the cut recurrence")
bad = subprocess.run([sys.executable, "-"], input=source.replace(token, "q[l][i]"),
                     text=True, capture_output=True)
if (bad.returncode == 0 or "AssertionError" not in bad.stderr
        or "in diagonals" not in bad.stderr):
    raise RuntimeError("Expected rejection by the diagonal identity check")
print("PASS. Normal output matched and the altered cut recurrence failed.")
