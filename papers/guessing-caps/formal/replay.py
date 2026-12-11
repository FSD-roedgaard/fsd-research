"""Compile the published source closure into an empty directory, then inspect the endpoints."""
from pathlib import Path
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import json
import os
import shutil
import subprocess

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("work", type=Path)
parser.add_argument("--jobs", type=int, default=1)
parser.add_argument("--lean", default="lean")
args = parser.parse_args()
if args.jobs < 1:
    parser.error("--jobs must be positive")
lean = shutil.which(args.lean)
if not lean:
    parser.error("Lean is not on PATH")
version = subprocess.check_output([lean, "--version"], text=True)
if "version 4.19.0" not in version:
    parser.error("use the pinned Lean toolchain")
work = args.work.resolve()
work.mkdir(parents=True, exist_ok=False)
deps = os.environ.get("LEAN_PATH")
if not deps:
    parser.error("set LEAN_PATH to the compiled Mathlib package search path")
public_paths = [str(Path(entry).resolve()) for entry in deps.split(os.pathsep) if entry]
env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), *public_paths]))
graph = json.loads((root / "modules.json").read_text())
def compile_one(name):
    source = work / (name + ".lean")
    shutil.copyfile(root / "modules" / source.name, source)
    p = subprocess.run([lean, "-j1", "-s", "524288", "-o", name + ".olean", source.name],
                       cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    (work / (name + ".log")).write_text(p.stdout)
    if p.returncode or "sorryAx" in p.stdout:
        raise RuntimeError(name + " failed: " + p.stdout[-2500:])
    return name
done = set()
active = {}
with ThreadPoolExecutor(args.jobs) as pool:
    while len(done) < len(graph):
        for name, imports in graph.items():
            if len(active) >= args.jobs:
                break
            if name not in done and name not in active.values() and set(imports) <= done:
                active[pool.submit(compile_one,name)] = name
        if not active:
            raise RuntimeError("cycle in module graph")
        finished, _ = wait(active, return_when=FIRST_COMPLETED)
        for task in finished:
            name = task.result()
            active.pop(task)
            done.add(name)
            print("built",name,flush=True)
print("Built all", len(graph), "modules from the published sources.")
for name in ['FrontierSegments', 'SharpError']:
    print((work / (name + ".log")).read_text())
