"""Single-command independent replay with fresh local catalog and cross-check."""
from pathlib import Path
import subprocess,sys,tempfile,os
import platform

if sys.version_info<(3,10) or not __debug__:
    raise SystemExit("Use CPython 3.10+ with assertions enabled")

here=Path(__file__).resolve().parent
cc=os.environ.get("CXX","c++")
print("CPython",platform.python_version(),platform.machine())
print(subprocess.check_output([cc,"--version"],text=True).splitlines()[0])

with tempfile.TemporaryDirectory(prefix="confirm-") as tmp:
    exe=Path(tmp)/"enum"
    subprocess.run([cc,"-std=c++17","-O3","-Wall","-Wextra",str(here/"independent6.cpp"),"-o",str(exe)],check=True)
    delta=Path(tmp)/"derived.txt"
    delta.write_bytes(subprocess.check_output([str(exe)]))
    assert delta.read_bytes()==(here/"independent6.txt").read_bytes()
    print("PASS complete local enumeration matches independent6.txt")
    for line in delta.read_text().splitlines():
        if not line.startswith("space "):
            print(line)
    for f in ("independent7","check_upper"):
        msg=subprocess.check_output([sys.executable,"-B",str(here/(f+".py")),str(delta)])
        assert msg==(here/(f+".txt")).read_bytes()
        print(msg.decode(),end="")
        print("PASS transcript byte comparison",f)
    reference=here.parent/"vector"/"six.txt"
    if reference.is_file():
        sys.argv=[sys.argv[0],str(delta)]
        sys.dont_write_bytecode=True
        import independent7 as t
        catalog=set()
        for line in reference.read_text().splitlines():
            if line.startswith("W "):
                p,h=map(int,line.split()[1:])
                catalog.add(t.basis((*t.B6,p,h)))
        assert set(t.cats)==catalog
        print("PASS independent local catalog equals primary catalog as full vector spaces")
    else:
        print("Primary catalog absent. Comparison to primary computation skipped.")

