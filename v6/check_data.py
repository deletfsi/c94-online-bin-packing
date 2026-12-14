"""Cross-check the exact certificate against both encodings in the Lean sources."""
from fractions import Fraction as F
from pathlib import Path
import json, os, re, tempfile
import generate as g

def lines(path):
    for line in path.read_text().splitlines():
        if line.startswith('  ⟨'):
            assert line[-1] in ',]'
            yield line[2:-1]

def read(folder):
    ps = {}
    for row in (folder/'proportions').read_text().splitlines():
        j, i, x = row.split()
        if F(x): ps.setdefault(int(j), {})[int(i)] = F(x)
    ds = [tuple(map(F,r.split())) for r in (folder/'duals').read_text().splitlines()]
    return ps, ds

def main():
    assert __debug__
    here = Path(__file__).resolve().parent
    os.chdir(here)
    p,d = read(Path('certificate'))
    p0, d0 = read(Path('search/seed'))
    assert p.keys() == p0.keys() and len(p)==983 and len(d)==len(d0)==3000
    assert [a[:2] for a in d] == [a[:2] for a in d0]
    print('Changed quota vectors:',sum(p[j]!=p0[j] for j in p),
          'Changed dual rows:',sum(a!=b for a,b in zip(d,d0)),flush=True)
    g.setup(Path('certificate'))
    chart = Path('formal/endpoint/Chart.lean')
    assert list(lines(chart)) == [g.column(j) for j in range(2,984)]
    assert 'def tinyChart : Column := '+g.column(984) in chart.read_text().splitlines()
    print('983 exact compressed columns match.',flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/'packets.json'
        g.create_packets(path,'1.569206000001',int(os.getenv('JOBS','2')))
        data=json.loads(path.read_text())
    assert len(data)==3000
    known=set()
    for i in range(100):
        source = Path(f'formal/endpoint/K{i:02d}.lean').read_text()
        for tag,idx,body in re.findall(r'^def ([rb])([0-9]+) : (?:Record|Parcel) := (.*)$',source,re.M):
            idx=int(idx)
            assert (tag,idx) not in known and body==data[idx][int(tag=='b')], (tag,idx)
            known.add((tag,idx))
    assert len(known)==6000
    ps=[body for j in range(78) for body in lines(Path(f'formal/C94/Part{j:02d}.lean'))]
    assert ps==[r[1] for r in data]
    print('PASS. 3000 record definitions, 3000 parcel definitions and 3000 list entries match.')

if __name__ == '__main__':
    main()
