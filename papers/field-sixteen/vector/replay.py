"""Rebuild both exhaustive steps with no stored positive cases passed to the search."""
import sys, subprocess, tempfile, platform, shutil, os, resource, time
from pathlib import Path

here=Path(__file__).resolve().parent
if not __debug__ or sys.version_info < (3,10):
    raise SystemExit("Use CPython 3.10+ with assertions enabled")
cc=shutil.which(os.environ.get("CXX","c++"))
if cc is None:raise SystemExit("Set CXX to a C++17 compiler executable")
print("Runtime",platform.python_version(),platform.system(),platform.machine(),flush=True)
print(subprocess.check_output([cc,"--version"],text=True).splitlines()[0],flush=True)

def charge(cmd):
    t=time.monotonic()
    p=subprocess.run(cmd,check=True,stdout=subprocess.PIPE)
    print("One local process, wall seconds %.3f"%(time.monotonic()-t),flush=True)
    return p.stdout

with tempfile.TemporaryDirectory(prefix="field-") as d:
    exe=Path(d)/"six"
    subprocess.run([cc,"-std=c++17","-O3","-Wall","-Wextra",str(here/"six.cpp"),"-o",str(exe)],check=True)
    rows=charge([str(exe)])
    assert rows==(here/"six.txt").read_bytes()
    print("PASS six-bit transcript byte comparison",flush=True)
    fresh=Path(d)/"fresh.txt"
    fresh.write_bytes(rows)
    print("case / first planes / max L dim / spaces / survivors / successes",flush=True)
    for row in rows.decode().splitlines():
        if row.startswith("summary"):print(row,flush=True)
    result=charge([sys.executable,"-B",str(here/"hyperplanes.py"),str(fresh)])
    assert result==(here/"seven.txt").read_bytes()
    print(result.decode(),end="")
    print("PASS seven-bit transcript byte comparison")
    print("OS child peak RSS including compiler, native units",resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
