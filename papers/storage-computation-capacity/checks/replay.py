"""Recompute existing controls and require two deliberately corrupted checks to fail."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent


def invoke(args, **kwargs):
    return subprocess.run(args, capture_output=True, **kwargs)


def check_source(argv, expected):
    result = invoke(argv, check=True)
    if result.stdout != expected.read_bytes():
        raise SystemExit(f"Output disagrees with {expected.name}")
    print(f"PASS  {expected.name} (byte comparison)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", default=os.environ.get("CXX", "c++"))
    options = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        stage = Path(directory)
        flags = [options.compiler, "-std=c++17", "-O2"]
        for name in ("finite-circuits", "periods"):
            exe = stage / name
            invoke([*flags, str(ROOT / (name + ".cpp")), "-o", str(exe)], check=True)
            if name == "finite-circuits":
                check_source([str(exe)], ROOT / "finite-circuits.expected.json")
            else:
                line = invoke([str(exe)], check=True).stdout.decode().strip()
                if not line.startswith("PASS all 65536"):
                    raise SystemExit(line)
                print(line)
        for suite in ("gram", "sparse"):
            check_source([sys.executable, "-B", str(ROOT / (suite + ".py"))],
                         ROOT / (suite + ".expected.json"))
        # Excluding exact equality rejects legal circuits. Require the original C++ guard's exit code.
        source = (ROOT / "finite-circuits.cpp").read_text()
        old = "if (lhs>rhs) return 2;"
        if source.count(old) != 1:
            raise SystemExit("Missing finite moment guard")
        mutant = stage / "bad.cpp"
        mutant.write_text(source.replace(old, "if (lhs>=rhs) return 2;"))
        exe = stage / "bad"
        invoke([*flags, str(mutant), "-o", str(exe)], check=True)
        if invoke([str(exe)]).returncode != 2:
            raise SystemExit("The invalid strict strengthening survived")
        print("PASS  strict finite-moment mutation rejected at its equality guard (exit 2)")
        # Increment the Gram norm formula; distinguish the intended assertion from other script failures.
        source = (ROOT / "gram.py").read_text()
        old = "assert sum(v*v for v in t[1:]) == comb(2*d,d)*comb(m+d,2*d+1)"
        if source.count(old) != 1:
            raise SystemExit("Missing Gram norm guard")
        mutant = stage / "bad_gram.py"
        mutant.write_text(source.replace(old, old + ' + 1, "mutated Gram norm"'))
        failure = invoke([sys.executable, "-B", str(mutant)])
        if failure.returncode == 0 or b"AssertionError: mutated Gram norm" not in failure.stderr:
            raise SystemExit("The invalid Gram norm did not fail at the expected guard")
        print("PASS  off-by-one polynomial norm mutation rejected at its assertion")


if __name__ == "__main__":
    main()
