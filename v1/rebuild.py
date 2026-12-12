"""Generate the new table from the pinned Song input with four rational substitutions."""
from fractions import Fraction as F
from pathlib import Path
import sys
root=Path(__file__).resolve().parent
if not __debug__:raise RuntimeError("assertions required")
def rebuild(out):
    base=root/'baseline'
    out.mkdir(exist_ok=True,parents=True)
    for file in sorted(base.iterdir()):
        if file.name!='proportions':
            (out/file.name).write_bytes(file.read_bytes())
    seen=set()
    with (out/'proportions').open('w',encoding='ascii',newline='\n') as wf:
        for line in (base/'proportions').read_text().splitlines():
            j,i,q=line.split()
            j,i,q=int(j),int(i),F(q)
            if j in (309,312):
                assert i in (1,2)
                seen.add((j,i))
                q+=F(1 if i==2 else -1,300000)
                assert 0<q<1
            print(j,i,q,file=wf)
    assert seen=={(309,1),(309,2),(312,1),(312,2)}
    for f in (root/'certificate').iterdir():
        assert (out/f.name).read_bytes()==f.read_bytes(), f.name
    print('Rebuilt the eight certificate files byte for byte.')
if __name__=='__main__':
    dest=Path(sys.argv[1]).resolve()
    if dest in (root/'certificate',root/'baseline'): raise ValueError('Choose a separate output directory.')
    rebuild(dest)
