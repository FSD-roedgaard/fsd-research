"""Replay the four finite suites and test sensitivity to a wrong coefficient."""
import sys
from pathlib import Path
import subprocess
if not __debug__:
    raise SystemExit('Enable Python assertions')
here=Path(__file__).resolve().parent
for name in ('transfer_check','audit_check','strict_check','split_check'):
    code=here/(name+'.py')
    result=subprocess.run([sys.executable,'-B',str(code)],check=True,stdout=subprocess.PIPE,text=True)
    if result.stdout.splitlines()!=code.with_suffix('.txt').read_text().splitlines():
        raise SystemExit('Output mismatch in '+name)
    print(name, 'matches expected output')
original=(here/'transfer_check.py').read_text()
wrong=original.replace('h**(m*r[d].numerator)', 'h**(m*(r[d].numerator+100))',1)
assert original!=wrong
result=subprocess.run([sys.executable,'-B','-c',wrong],text=True,capture_output=True)
assert result.returncode!=0 and 'AssertionError' in result.stderr
print('PASS negative control rejected a false strengthened entropy bound')
