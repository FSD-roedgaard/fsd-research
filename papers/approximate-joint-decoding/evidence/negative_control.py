"""A one-unit change in one calibrated row must violate the exact character constraint."""
import gzip
import json
from pathlib import Path
import tempfile
import subprocess
import sys
root = Path(__file__).resolve().parent
data = json.loads(gzip.decompress((root / "two_ternary.json.gz").read_bytes()))
data["F"][0][0] += 1
with tempfile.TemporaryDirectory() as directory:
    mutated = Path(directory) / "mutated.json.gz"
    mutated.write_bytes(gzip.compress(json.dumps(data).encode(),mtime=0))
    result = subprocess.run([sys.executable,"-B",str(root / "verify_transport.py"),str(mutated)],
                            capture_output=True,text=True)
    if not result.returncode or "assert len(set(ss))==1" not in result.stderr:
        raise SystemExit("unexpected result from mutated calibration")
print("Rejected a one-unit calibration error in the ternary table.")
