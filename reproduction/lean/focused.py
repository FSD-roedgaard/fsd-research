"""Recompile the selected internal declarations, never consuming prebuilt project objects."""
from pathlib import Path
import re,os,subprocess,tempfile,sys
P=Path(__file__).resolve().parent
engine=os.environ.get('FSD_LEAN','lean')
print(subprocess.check_output([engine,'--version'],text=True).strip(),flush=True)
root=P.parent.parent/'papers'
plan={'graph-bent':'Eliminate GateElimination Characterization Bent Filtered Quadratic Transfer Exact Cubic Full',
'preprocessed-matrix':'MatrixBound MatrixUpper','symmetric-quartics':'Quartic','boolean-recovery':'Boolean'}
with tempfile.TemporaryDirectory() as temp:
    env=dict(os.environ,FSD_LEAN=engine,LEAN_PATH=temp+os.pathsep+os.environ['LEAN_PATH'])
    names=[]
    for paper,items in plan.items():
        for mod in items.split():
            f=root/paper/'lean'/(mod+'.lean')
            assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',f.read_text())
            print('Checking',mod,flush=True)
            r=subprocess.run([engine,'-j2','-s','524288','--root='+str(f.parent),'-o',str(Path(temp)/(mod+'.olean')),str(f)],env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            print(r.stdout,end='',flush=True)
            assert not r.returncode and not re.search(r'sorryAx|Lean.ofReduceBool|error:|warning:',r.stdout)
            pairs=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",r.stdout)
            assert len(pairs)==f.read_text().count('#print axioms')
            for n,ax in pairs:
                assert not set(ax.split(', '))-{'propext','Classical.choice','Quot.sound'}
                names.append(n)
    print('PASS',len(names),'declaration reports',flush=True)
    if '--trace' in sys.argv:
        subprocess.run([sys.executable,'-B',str(P/'dependencies.py'),'-m','Full','-m','MatrixUpper','-m','Quartic','-m','Boolean',*names],env=env,check=True)
