"""Offline consistency checks for the accompanying mathematical paper."""
from pathlib import Path
import subprocess, sys, tempfile, os

ROOT = Path(__file__).resolve().parent / "evidence"
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
if sys.argv[1:] not in [[], ["--python-only"]]:
    raise SystemExit("Usage: python3 replay.py [--python-only]")
def check(cmd, target):
    observed = subprocess.check_output(cmd, cwd=ROOT, stderr=subprocess.STDOUT)
    if observed.replace(b"\r\n",b"\n") != (ROOT/target).read_bytes().replace(b"\r\n",b"\n"):
        raise ValueError("Record differs for " + target)
    print("PASS",target)
for name in ["comb","repair"]:
    check([sys.executable, "-I", "-B", name+".py"],name+".txt")
with tempfile.TemporaryDirectory() as td:
    # Reject a changed four-record certificate. Trigger the targeted assertion.
    damaged = Path(td)/"control.py"
    src = (ROOT/"repair.py").read_text()
    marker = "assert cost == Q(1, 6) and gap == Q(1677001, 3577920)"
    if src.count(marker)!=1: raise ValueError("Missing mutation point")
    damaged.write_text(src.replace(marker,marker.replace("1677001","1677002")))
    test = subprocess.run([sys.executable,"-I","-B",str(damaged)],capture_output=True)
    if test.returncode == 0 or b"AssertionError" not in test.stderr or b"1677002" not in test.stderr:
        raise ValueError("Control failed")
    print("PASS rejected the changed separation certificate")
if "--python-only" in sys.argv:
    print("NOT RUN Lean")
else:
    lean=os.environ.get("LEAN","lean")
    version=subprocess.check_output([lean,"--version"], text=True)
    if "version 4.19.0," not in version:
        raise ValueError("The recorded Lean version is 4.19.0")
    for name in ["Completion","Nesting","Spectral"]:
        check([lean,"-j2","-DwarningAsError=true",name+".lean"],name+".log")
    print("PASS supporting lemmas only")
