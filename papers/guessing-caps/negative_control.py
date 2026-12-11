"""A one-unit change of the constant term must break the quintic certificate."""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

source = (Path(__file__).resolve().parent / "three_word_algebra.py").read_text()
needle = "-352*g+128"
assert source.count(needle) == 2
with TemporaryDirectory() as directory:
    bad = Path(directory) / "altered.py"
    bad.write_text(source.replace(needle, "-352*g+127"))
    check = subprocess.run([sys.executable, "-B", str(bad)], capture_output=True,text=True)
    if not check.returncode or "sp.discriminant" not in check.stderr or "AssertionError" not in check.stderr:
        raise SystemExit("unexpected mutation behavior")
print("Rejected unit decrement to the stated quintic's constant coefficient.")
