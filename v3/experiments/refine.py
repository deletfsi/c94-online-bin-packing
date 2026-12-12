from oracle import *
import shutil
out=Path(sys.argv[1]);shutil.copytree(base,out,dirs_exist_ok=True)
ex=[i for i,(x,y,*_) in enumerate(rows) if i>1890 and x not in cuts and rows[i][2:]==rows[i-1][2:] and k[i-1]==k[i] and f[i]==f[i-1]==1]
ar=[list(row) for row in rows]
cuts2={int(s.split(':')[0]):int(s.split(':')[1]) for s in sys.argv[2:]}
tot=sum(cuts2.values())-len(cuts2)
assert tot<=len(ex)
for i in sorted(ex[:tot],reverse=True):
 ar[i-1][1]=ar[i][1];del ar[i]
for i,n in sorted(cuts2.items(),reverse=True):
 assert f[i]==1 and i<1890
 x,y,*uv=ar[i]
 ar[i:i+1]=[[x+(y-x)*k/n,x+(y-x)*(k+1)/n]+uv for k in range(n)]
assert len(ar)==len(rows)
(out/'duals').write_text(''.join(' '.join(map(str,row))+'\n' for row in ar))
