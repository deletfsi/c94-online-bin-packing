"""Record the exact set of inputs used by the development build.
Use check_lean.sh to rebuild a clean copy. This script is an evidence check only.
"""
import sys, hashlib, csv, subprocess
from pathlib import Path
import build

def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()

def check(work, path):
    if not __debug__:
        raise RuntimeError("assertions required")
    mod = build.sources()
    deps = build.graph(mod)
    seen=set()
    def visit(n):
        if n not in seen:
            seen.add(n)
            for m in deps[n]: visit(m)
    visit("Complete")
    assert set(mod)==seen and len(mod)==317
    log = work/'log'
    src = work/'source'
    obj = work/'out'
    objfile={n:obj/build.relative(n).with_suffix('.olean') for n in mod}
    assert set(objfile.values())==set(obj.rglob('*.olean'))
    assert {src/build.relative(n) for n in mod}==set(src.rglob('*.lean'))
    assert set(mod.values())==set(build.FORMAL.rglob("*.lean"))
    reports=[]
    with path.open('w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(['module','source','source_sha256','development_olean_sha256','log_bytes','direct_project_dependencies'])
        for n,p in sorted(mod.items()):
            s=src/build.relative(n)
            assert s.read_bytes()==p.read_bytes(),n
            o=objfile[n]
            assert o.stat().st_size>0 and o.stat().st_mtime_ns>=s.stat().st_mtime_ns,n
            assert all(objfile[m].stat().st_mtime_ns<o.stat().st_mtime_ns for m in deps[n]),n
            txt=(log/(n+'.txt')).read_text()
            assert 'warning:' not in txt and 'error:' not in txt,n
            if n in build.REVIEWS:
                subprocess.run([sys.executable,str(build.HERE/'audit.py'),n+'.lean',str((log/(n+'.txt')).resolve())],cwd=src,check=True)
                reports.extend(z.split()[-1] for z in s.read_text().splitlines() if z.startswith('#print axioms '))
            w.writerow([n,p.relative_to(build.HERE),sha(p),sha(o),len(txt.encode()),' '.join(sorted(deps[n]))])
    print('PASS',len(mod),'sources and outputs, zero build warnings or errors,',len(reports),'audit reports,',len(set(reports)),'distinct names.')
if __name__=='__main__':
    check(Path(sys.argv[1]),Path(sys.argv[2]))
