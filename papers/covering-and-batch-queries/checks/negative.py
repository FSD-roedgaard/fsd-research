"""Reject an erroneous nonempty intersection in the finite five-pair test."""
from pathlib import Path
import subprocess
import sys
import tempfile
here = Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as directory:
    work = Path(directory)
    source = (here / 'levels.py').read_text()
    old = 'if not candidates: break'
    assert source.count(old) == 1
    (work / 'test.py').write_text(source.replace(old, 'if not candidates:\n                        candidates = {0}\n                        break'))
    output = subprocess.check_output([sys.executable, '-B', 'test.py'], cwd=work, text=True)
    rows = output.splitlines()
    if len(rows) != 20 or not all(row.split()[6] == '1' for row in rows):
        raise SystemExit('wrong mutation signature')
    if output.strip() == (here / 'levels.expected.txt').read_text().strip():
        raise SystemExit('spurious survivor was accepted')
print('PASS introduced spurious polar survivor rejected on 20 levels')
