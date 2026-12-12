"""Rebuild only the focused project import closure in a new directory. Python 3.9+."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
CONFIG = json.loads((HERE / 'targets.json').read_text())
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def import_names(source):
    return re.findall(r'^import[ \t]+([\w.]+)[ \t]*$', source, flags=re.M)


def compile_file(name, work, lean, env):
    args = [str(lean), '-j1', '-s', '524288', '-o', name + '.olean', name + '.lean']
    result = subprocess.run(args, cwd=work, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    (work / (name + '.log')).write_text(result.stdout)
    if result.returncode or 'sorryAx' in result.stdout:
        raise RuntimeError(name + ' failed:\n' + result.stdout[-4000:])
    for listed in re.findall(r'depends on axioms: \[([^\]]+)\]', result.stdout):
        if set(listed.split(', ')) - AXIOMS:
            raise RuntimeError(name + ' introduced ' + listed)
    return result.stdout


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--work', type=Path, required=True, help='a new working directory')
    parser.add_argument('--target',choices=['all',*CONFIG['profiles']],default='all',help='select a focused complete proof component')
    parser.add_argument('--jobs', type=int, default=2)
    parser.add_argument('--lean', default=os.environ.get('LEAN_BIN', 'lean'))
    parser.add_argument('--public-path', default=os.environ.get('MATHLIB_OLEAN_PATH') or os.environ.get('LEAN_PATH'))
    parser.add_argument('--prepare-only', action='store_true', help='stage sorted project module closure without invoking Lean')
    args=parser.parse_args()
    selected=CONFIG if args.target=='all' else CONFIG['profiles'][args.target]
    work=args.work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    source_map=json.loads((HERE / 'source-map.json').read_text())
    for entry,info in source_map.items():
        f=HERE / entry if entry.startswith('generation/') else HERE / 'sources' / (entry+'.lean')
        if hashlib.sha256(f.read_bytes()).hexdigest()!=info['sha256']:
            raise ValueError('Sealed file mismatch: '+entry)
    for f in (HERE/'sources').glob('*.lean'):
        target=work/f.name
        if target.exists() and target.read_bytes()!=f.read_bytes():
            raise ValueError('Conflicting staged module: '+f.name)
        shutil.copyfile(f,target)
    graph={}
    all_imports=set()
    def visit(name):
        if name in graph:
            return
        src=(work/(name+'.lean')).read_text()
        graph[name]=[]
        for dep in import_names(src):
            if dep.startswith(('Mathlib.', 'Lean.', 'Std.', 'Init.')) or dep in ('Lean','Std','Init'):
                all_imports.add(dep)
            else:
                graph[name].append(dep)
                visit(dep)
    for endpoint in selected['endpoints']: visit(endpoint)
    (work/'project-closure.json').write_text(json.dumps(graph,indent=2)+'\n')
    (work/'public-imports.txt').write_text('\n'.join(sorted(all_imports))+'\n')
    print(f"Staged {len(graph)} project modules for {CONFIG['package']}",flush=True)
    if args.prepare_only: return
    lean=shutil.which(args.lean)
    if not lean: raise SystemExit('Lean 4.19.0 unavailable')
    version=subprocess.check_output([lean,'--version'],text=True)
    print(version.strip(),flush=True)
    if 'version 4.19.0,' not in version: raise SystemExit('Lean version mismatch')
    paths=[str(Path(p).resolve()) for p in (args.public_path or '').split(os.pathsep) if p]
    if not paths: raise SystemExit('Run under lake env, or specify compiled public dependencies with --public-path')
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(work),*paths]))
    queue=list(graph); complete=set(); active={}
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while queue or active:
            for name in list(reversed(queue)):
                if len(active)>=args.jobs: break
                if all(dep in complete for dep in graph[name]):
                    active[pool.submit(compile_file,name,work,lean,env)]=name
                    queue.remove(name)
            if not active: raise ValueError('Cyclic project imports')
            done,_=wait(active,return_when=FIRST_COMPLETED)
            for fut in done:
                name=active.pop(fut)
                fut.result()
                print('BUILT '+name,flush=True)
                complete.add(name)
    audit=''.join('import '+m+'\n' for m in selected['endpoints'])
    for decl in selected['declarations']:
        audit+='#check @'+decl+'\n#print axioms '+decl+'\n'
    (work/'PackageAudit.lean').write_text(audit)
    transcript=compile_file('PackageAudit',work,lean,env)
    audited=set(re.findall(r"'([^']+)' (?:depends on axioms:|does not depend on any axioms)",transcript))
    if audited!=set(selected['declarations']): raise ValueError('Incomplete named axiom audit')
    print(transcript,flush=True)
    mutant=selected['mutation']
    text=(work/(mutant['module']+'.lean')).read_text()
    if text.count(mutant['old'])!=1: raise ValueError('Mutation anchor mismatch')
    (work/'Mutant.lean').write_text(text.replace(mutant['old'],mutant['new']))
    result=subprocess.run([lean,'-j1','-s','524288','Mutant.lean'],cwd=work,env=env,
                          stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    (work/'mutation.log').write_text(result.stdout)
    if not result.returncode or 'error: type mismatch' not in result.stdout or '2 - C06Limit.binaryEntropy' not in result.stdout or 'does not exist' in result.stdout:
        raise ValueError('Mutation was not rejected by proof checking')
    print('REJECTED '+mutant['description'],flush=True)
    print(f'PASS {len(complete)} project modules and {len(audited)} final declaration audits',flush=True)


if __name__=='__main__':
    main()
