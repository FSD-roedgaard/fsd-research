"""Replay the exact finite checks and a deliberately false assertion."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit("Run without -O or PYTHONOPTIMIZE.")
tests = ['cutoff_interval', 'finite_controls', 'designs', 'four_exact', 'four_moments', 'four_symbol', 'moment_identities', 'ternary_cutoff', 'ternary_reference', 'ternary_robust_lower']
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
    target = copy / 'designs.py'
    source = target.read_text()
    original = 'counts[2] == (20,20)'
    replacement = 'counts[2] == (21,21)'
    assert source.count(original) == 1
    target.write_text(source.replace(original, replacement))
    failed = subprocess.run([sys.executable, "-B", target.name], cwd=copy,
                            capture_output=True)
    if failed.returncode == 0 or b"AssertionError" not in failed.stderr:
        raise SystemExit("The altered claim did not produce the expected assertion failure.")
    print("PASS deliberately altered assertion rejected")
