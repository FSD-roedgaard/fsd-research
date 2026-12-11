"""Opt-in substitution of a kernel-checked proof of one existing Mathlib theorem."""
from pathlib import Path
import hashlib

ORIGINAL = 'eda826fa0b43df9498b9c1111bc3da1901a44b63eab0786f3e699c51db5adb75'
STAGED = 'a9fb406a9df4e76f22d49822da9780c731000ba2a3b474658c087cb5114f405d'
RELATIVE = 'Mathlib/Data/Nat/Digits.lean'

def stage(root):
    path = root / RELATIVE
    original = path.read_bytes()
    if hashlib.sha256(original).hexdigest() != ORIGINAL:
        raise ValueError('Unexpected original Nat.Digits')
    start = original.index(b'theorem ofDigits_eq_sum_mapIdx (')
    end = original.index(b'@[simp]\ntheorem ofDigits_nil', start)
    replacement = Path(__file__).with_name('NatDigitsProof.lean.inc').read_bytes()
    revised = original[:start] + replacement + original[end:]
    if hashlib.sha256(revised).hexdigest() != STAGED:
        raise ValueError('Unexpected staged Nat.Digits')
    path.write_bytes(revised)
    print('Opt-in temporary Nat.Digits proof substitution:', ORIGINAL, 'to', STAGED, flush=True)
