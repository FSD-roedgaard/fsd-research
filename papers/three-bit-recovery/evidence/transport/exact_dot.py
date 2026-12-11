"""Optional hardware-integer arithmetic for independently replaying the second prime."""
from pathlib import Path
import ctypes
import os
import shlex
import subprocess
import sys
import tempfile
import numpy as np

def checked_product(directory):
    name = 'exact_dot.dylib' if sys.platform == 'darwin' else 'exact_dot.so'
    shared = Path(directory) / name
    compiler = shlex.split(os.environ.get('CC', 'cc'))
    subprocess.run([*compiler, '-O3', '-std=c99', '-fPIC', '-shared', str(Path(__file__).with_suffix('.c')), '-o', str(shared)],check=True)
    fn = ctypes.CDLL(str(shared)).residue_product
    ptr = ctypes.POINTER(ctypes.c_uint16)
    fn.argtypes = [ptr, ptr, ptr, ctypes.c_size_t, ctypes.c_size_t, ctypes.c_size_t, ctypes.c_uint]
    fn.restype = None
    def mul(left, right, p):
        assert 0 < p <= 2048 and left.ndim == right.ndim == 2 and left.shape[1] == right.shape[0]
        assert 0 <= left.min() and left.max() < p and 0 <= right.min() and right.max() < p
        m,k = left.shape; n = right.shape[1]
        assert k*(p-1)**2 < 2**64 and 512*(p-1)**2 < 2**32
        x = np.ascontiguousarray(left,dtype=np.uint16); bt = np.ascontiguousarray(right.T,dtype=np.uint16)
        z = np.empty((m,n),dtype=np.uint16)
        fn(x.ctypes.data_as(ptr),bt.ctypes.data_as(ptr),z.ctypes.data_as(ptr),m,k,n,p)
        return z.astype(np.int64)
    return mul

if __name__ == '__main__':
    import check_weight_rank as audit
    with tempfile.TemporaryDirectory(prefix='recovery-modular-dot-') as stage:
        audit.large_product=checked_product(stage)
        a=np.array([[1,3],[1032,551]],dtype=np.int64)
        assert np.array_equal(audit.large_product(a,a.T,1033),a@a.T%1033)
        audit.check(Path(__file__).resolve().parents[1]/'frontier/three_bit_optimal.json')
    print('PASS all large matrix products recomputed in unsigned C-integer arithmetic.')
