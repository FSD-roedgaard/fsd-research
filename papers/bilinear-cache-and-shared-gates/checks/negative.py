"""Reject an off-by-one mutation in the predicted optimal hit count."""
from pathlib import Path
import subprocess
import tempfile
here = Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as directory:
    work = Path(directory)
    original = (here / 'field-tables.cpp').read_text()
    old = 'assert(best[u]*q*p==N*(p+q-1));'
    assert original.count(old) == 1
    (work / 'mutant.cpp').write_text('#include <cstdlib>\n' + original.replace(old, 'if (best[u]*q*p!=N*(p+q-1)+1) std::exit(24);'))
    subprocess.run(['c++', '-std=c++17', '-O3', 'mutant.cpp', '-o', 'test'], cwd=work, check=True)
    result = subprocess.run([str(work / 'test')], cwd=work)
    if result.returncode != 24:
        raise SystemExit('corrupted hit count was not rejected at its guard')
print('PASS off-by-one hit prediction rejected')
