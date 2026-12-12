"""Exact finite checks and deliberate one-unit mutation. Run without -O."""
import argparse
import subprocess
import sys
import tempfile
from pathlib import Path

if not __debug__:
    raise SystemExit('Disable Python optimization. Assertions are essential.')
root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--core-only',action='store_true',help='Only the four-bit converse verifier and its negative control')
args = parser.parse_args()

def check(file,*options):
    p = root / file
    print('CHECK',file,*options,flush=True)
    subprocess.run([sys.executable,'-B',p.name,*options],cwd=p.parent,check=True)

def control():
    import numpy as np
    p = root / 'certificates/four'
    with tempfile.TemporaryDirectory() as tmp:
        with np.load(p/'four.npz',allow_pickle=False) as witness:
            altered = {k:witness[k] for k in witness.files}
        altered['G0'][0] += 1
        filename = Path(tmp) / 'altered.npz'
        np.savez(filename,**altered)
        result = subprocess.run([sys.executable,'-B','verify_four.py',str(filename)],cwd=p,capture_output=True,text=True)
        if result.returncode == 0 or not any("AssertionError: ('"+reason+"'," in result.stderr for reason in ('normalization','difference')):
            raise RuntimeError('Expected an identity failure on the altered witness',result.stderr)
        print('PASS negative control rejected G0[0] + 1 in an exact coefficient test',flush=True)

check('certificates/four/verify_four.py')
control()
if not args.core_only:
    check('certificates/four/audit4.py')
    check('certificates/four/audit_faces.py')
    check('certificates/four/verify_open.py')
    check('certificates/four/verify_open.py','--second-prime')
    check('certificates/three/verify_optimal.py','three_bit_optimal.json')
    check('certificates/three/check_face_membership.py','three_bit_optimal.json')
    check('certificates/three/verify_weight_neighborhood.py','--integer')
    check('checks/rigidity.py')
    check('certificates/five/verify.py')
    check('certificates/five/crosscheck.py')
print('PASS requested finite computations. The analytic and operational arguments are written proofs.')
