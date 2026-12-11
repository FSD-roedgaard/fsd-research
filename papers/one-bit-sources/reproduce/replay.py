"""Replay the exact finite checks and a deliberately false assertion."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit("Run without -O or PYTHONOPTIMIZE.")
tests = ['check']
for name in tests:
    result = subprocess.run([sys.executable, "-B", name + ".py"], cwd=root,
                            capture_output=True, check=True)
    expected = root / (name + ".expected.txt")
    if not expected.exists():
        expected = root / "expected.json"
    if result.stdout != expected.read_bytes():
        raise SystemExit("Unexpected output for " + name)
    print("PASS " + name)

with tempfile.TemporaryDirectory() as directory:
    copy = Path(directory) / "source"
    shutil.copytree(root, copy)
    target = copy / 'check.py'
    source = target.read_text()
    original = 'deltas[0]-deltas[1] == tau'
    replacement = 'deltas[0]-deltas[1] == 2*tau'
    assert source.count(original) == 1
    target.write_text(source.replace(original, replacement))
    failed = subprocess.run([sys.executable, "-B", target.name], cwd=copy,
                            capture_output=True)
    if failed.returncode == 0 or b"AssertionError" not in failed.stderr:
        raise SystemExit("The altered claim did not produce the expected assertion failure.")
    print("PASS deliberately altered assertion rejected")
