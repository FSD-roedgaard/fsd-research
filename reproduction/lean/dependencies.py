"""Run Lean 4.19's kernel-declaration traversal on named declarations in compiled modules.

Usage with LEAN_PATH including all imports:
    python3 -B dependencies.py -m Module -m AlsoImported Namespace.result More.name

The positive control must be present and reported reachable from itself.
Any target reaching the substituted Mathlib theorem, or any nonstandard axiom,
raises an error. Imports and declarations are plain dot-separated identifiers.
"""
from pathlib import Path
import argparse, os, re, subprocess, tempfile
CHECK = 'Nat.ofDigits_eq_sum_mapIdx'
body = r'''
import Lean.Util.CollectAxioms
import Mathlib.Data.Nat.Digits
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [§propext, §Classical.choice, §Quot.sound]
  for name in [SYMBOLS] do
    if (env.checked.get.find? name).isNone then throwError "missing {name}"
    let st := (((CollectAxioms.collect name).run env).run {}).2
    if !(st.visited.contains name) then throwError "no traversal at {name}"
    for ax in st.axioms do
      unless allowed.contains ax do throwError "unexpected {ax} from {name}"
    let visitedDigits := st.visited.contains §Nat.ofDigits_eq_sum_mapIdx
    logInfo m!"{name} visits Nat.ofDigits_eq_sum_mapIdx = {visitedDigits}, standard axioms only"
    unless visitedDigits == (name == §Nat.ofDigits_eq_sum_mapIdx) do
      throwError "changed proof in {name} or failed positive control"
'''.replace('§',chr(96))

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('-m','--module',action='append',required=True)
    ap.add_argument('names',nargs='+')
    args=ap.parse_args()
    for name in args.names+args.module:
        if not all(re.fullmatch(r"[^\d\W][\w']*",part) for part in name.split('.')):
            ap.error("Use plain dotted Lean identifiers")
    if CHECK in args.names or len(set(args.names))!=len(args.names):
        ap.error("Use unique targets. The positive control is added automatically.")
    lean=os.environ.get('FSD_LEAN','lean')
    template="\n".join("import "+name for name in args.module)+body
    names=args.names+[CHECK]
    code=template.replace('SYMBOLS',', '.join(chr(96)+name for name in names))
    with tempfile.TemporaryDirectory(prefix='c07-deps-') as d:
        src=Path(d)/'Trace.lean'
        src.write_text(code)
        p=subprocess.run([lean,"-j2","-s","524288",str(src)],text=True,
                            stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(p.stdout,end='')
        if p.returncode:raise SystemExit(p.returncode)
        for n in names:
            want=n+" visits "+CHECK+" = "+str(n==CHECK).lower()+", standard axioms only"
            if want not in p.stdout:raise SystemExit('Missing diagnostic for '+n)
        print('PASS',len(args.names),'target declarations, plus explicit positive control')
if __name__=='__main__':
    main()
