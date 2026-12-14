"""Verify the mapping from delivered sources to saved proof logs. Does not invoke Lean."""
from pathlib import Path
import hashlib, csv, re, subprocess, sys, os
from fractions import Fraction as F
import build
from check_data import read
if not __debug__:
    raise RuntimeError("assertions required")
os.chdir(build.HERE)
r = Path('results')
mod = build.sources()
deps = build.graph(mod)
with (r/'graph.csv').open() as f:
    table = list(csv.DictReader(f))
assert len(table)==len(mod)==317 and {row['module'] for row in table}==set(mod)
seen=set()
def walk(n):
    if n in seen: return
    seen.add(n)
    for d in deps[n]: walk(d)
walk('Complete')
assert seen==set(mod)
for row in table:
    n=row['module']
    assert Path(row['source']).resolve()==mod[n]
    assert hashlib.sha256(mod[n].read_bytes()).hexdigest()==row['source_sha256']
    assert set(row['direct_project_dependencies'].split())==deps[n]
    assert int(row['log_bytes'])==((r/(n+'.txt')).stat().st_size if (r/(n+'.txt')).exists() else 0),n
print('PASS 317 files, imports and source hashes match saved proof graph.',flush=True)
compiled=set()
for name,total in [('first',288),('end',317)]:
    text=(r/(name+'.log')).read_text()
    assert text.strip().endswith('PASS '+str(total))
    assert not any(t in text for t in ['sorryAx','error:','warning:','FAILED:'])
    hits=re.findall(r"^\[(\d+)/(\d+)\] (\S+) (\S+)$",text,re.M)
    assert len(hits)==total and all(int(t)==total for _,t,_,_ in hits)
    used={n for _,_,n,a in hits if a=='reused'}
    new={n for _,_,n,a in hits if a!='reused'}
    assert used==compiled and not used.intersection(new)
    compiled.update(new)
assert compiled==seen
for n in build.REVIEWS:
    subprocess.run([sys.executable,'audit.py',str(mod[n].relative_to(build.HERE)),str(r/(n+'.txt'))],check=True)
log=(r/'replay.log').read_text()
replayed=set(re.findall(r'^PASS (\S+)$',log,re.M))
assert len(replayed)==36 and set(build.REVIEWS)<=replayed<=seen
trace=(r/'verified.trace').read_bytes()
assert hashlib.sha256(trace).hexdigest() in (r/'gmp.log').read_text()
lines=trace.decode().splitlines()
assert len(lines)==3000
end=F()
for i,line in enumerate(lines):
    n,x,y,u,g=line.split()
    assert int(n)==i and F(x)==end and F(x)<F(y)
    end=F(y)
    assert max(F(u),F(g))<=F('1.569206000001')
assert end==F(1,2)
p,d=read(Path('certificate'))
a,z=read(Path('search/start'))
assert len(p)==len(a)==983 and len(d)==len(z)==3000
assert [row[:2] for row in d]==[row[:2] for row in z]
assert sum(p[k]!=a[k] for k in p)==527 and sum(x!=y for x,y in zip(z,d))==550
for f in ('duals','proportions'):
    assert hashlib.sha256((Path('certificate')/f).read_bytes()).hexdigest() in (r/'discovery.log').read_text()
print('PASS Two build stages, 36 replay entries, 3000 clipped rows and V5-C.1 comparison.')
