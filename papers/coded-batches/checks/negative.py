"""Reject the false maximum 15 in place of 14 singleton innovations."""
from pathlib import Path
import subprocess
import sys
import tempfile
here = Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as directory:
    work = Path(directory)
    original = (here / 'check.py').read_text()
    old = '[14,22,38,70]'
    assert original.count(old) == 1
    (work / 'batch.py').write_bytes((here / 'batch.py').read_bytes())
    (work / 'test.py').write_text(original.replace(old, '[15,22,38,70]'))
    result = subprocess.run([sys.executable, '-B', 'test.py'], cwd=work, capture_output=True)
    if result.returncode == 0 or b'[15,22,38,70]' not in result.stderr or b'AssertionError' not in result.stderr:
        raise SystemExit('incorrect maximum was not rejected at its guard')
print('PASS incorrect maximum 15 rejected')
