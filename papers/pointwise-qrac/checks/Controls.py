"""Deliberately corrupt three statements in memory. Never edits the supplied code."""
from pathlib import Path
import contextlib, io
if not __debug__: raise SystemExit('Run without -O.')
body=Path(__file__).with_name('qrac_exact.py').read_text(encoding='utf-8')
changes=[
 ('duplicate a Clifford generator', 'kron(Z,Y),kron(Z,Z)', 'kron(Z,Y),kron(Z,Y)', 'linear((1,mm(A,B))'),
 ('reverse flag answer','-1 if i==(j+1)%n else 1','1 if i==(j+1)%n else 1','set(success)=='),
 ('shift dual denominator','upper_sq=F(1,20)','upper_sq=F(1,21)','a*a+b*b/h==upper_sq')]
for label,old,new,needle in changes:
    if body.count(old)!=1: raise ValueError(label)
    changed=body.replace(old,new)
    code=compile(changed,'<control>','exec')
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            exec(code,{'__name__':'__main__'})
    except AssertionError as err:
        tb=err.__traceback__
        while tb.tb_next: tb=tb.tb_next
        line=changed.splitlines()[tb.tb_lineno-1]
        if needle not in line: raise
        print('REJECTED as intended |',label,'|',line.strip())
    else: raise ValueError('Undetected change: '+label)
print('PASS all three negative controls')
