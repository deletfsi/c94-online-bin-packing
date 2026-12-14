"""Compare *every* temporal menu with a direct type-by-type construction.
This also exercises midpoints instead of using the pricing sweep's left endpoints."""
from fractions import Fraction as F
from pathlib import Path
from exact import model,read,weights
from temporal import prove
import sys
if not __debug__: raise RuntimeError("enable assertions")
folder=Path("certificate")
m=model(folder/"bounds",folder/"proportions",folder/"bands")
b,p,cuts,B,res=m
grid=[(F(q),F(i,50000)) for q,i in zip(
    ('49/100','29/60','4773/10000','47/100','7/15','11/24','9/20','69/160','41/100','753/2000'),
    (441,819,1197,1512,1701,2500,3100,4400,5750,7950))]
half=F(1,2)
g=F(11,20)
vol={j:[(res[i] if j==984 else i*b[j-1],f) for i,f in p[j].items()] for j in p}
toll={V:max([F(0)]+[e for q,e in grid if V>1-q]) for j in p for V,f in vol[j] if V>half}
mean={j:sum(i*f for i,f in p[j].items()) for j in p}
midpoint={}
seen=0
def direct(h,row,rho,unit,gap):
    global seen
    if not 1342<=h<=2097:return
    x,y,u,v,w=row
    t=(x+y)/2
    k=next(j for j in range(2,985) if j==984 or b[j]<t)
    # Note the ordering below: for t in class k, classes 2,...,k-1 have b_j ≥ t.
    assert all(not x<c<y for c in cuts)
    whole=[(half,w)]+[(1-q,w+e) for q,e in grid]
    rem=[]
    for j,ls in vol.items():
        if j==k and k<=342:
            whole.append((x,v))
            if b[j]<x:whole.append((b[j],u))
            rem.append((b[j],u))
            continue
        X=sum((f for V,f in ls if V<=t),F(0))
        q=F(49,100);d=F(0);best=F(0)
        if j>342 and X:
            for qq,e in grid:
                Y=sum((f for V,f in ls if t<V<=qq),F(0))
                price=min(X*e,Y*g)
                if price>best:
                    best=price
                    q=qq
                    d=best/X
            assert d*X<=g*sum(f for V,f in ls if t<V<=q)
            assert d<=dict(grid)[q] and d+w+v-u<=1 and 2*d+g<=1 and g<=w
        z=F(0)
        for V,f in ls:
            if V>half:cost=1 if V>=1-t else w+toll[V]
            else:cost=1-w-d if V<=t else 1
            assert 0<=cost<=1
            z+=f*cost
        if j==984:
            assert z/B*m.factor(x,y)==rho
        else:
            proxy=(b[j],z/mean[j])
            whole.append(proxy)
            if j>=k:rem.append(proxy)
        if h==1855 and j in [612,709,762]:
            print('class',j,'q',q,'discount',d,'per item',float(z/mean[j]),flush=True)
    assert sorted(whole)==sorted(unit) and sorted(rem)==sorted(gap),h
    if h==1855:
        indices=[342,342,612,612,709,762,786]
        amount=sum(dict(whole)[b[j]] for j in indices)+rho*(1-sum(b[j] for j in indices))
        print('row 1855 temporal pattern price',amount,float(amount),flush=True)
    seen+=1
if __name__=="__main__":
    prove(folder,F(sys.argv[1]),sys.argv[2],inspect=direct)
    assert seen==756
    print('PASS 756 midpoint checks, every price in both menus and the tiny density')
