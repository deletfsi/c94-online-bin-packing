"""Exact finite verification of the additional chronological charging cases."""
from pathlib import Path
from fractions import Fraction as F
from bisect import bisect_right
from functools import lru_cache
import sys,time,os
from exact import model, read, ONE, HALF, THIRD, validate_dual, price, apply_anchors, bisect_left, additive_bound
if not __debug__: raise RuntimeError("assertions required")
laws=[('49/100', 441), ('29/60', 819), ('4773/10000', 1197), ('47/100', 1512), ('7/15', 1701), ('11/24', 2500), ('9/20', 3100), ('69/160', 4400), ('41/100', 5750), ('753/2000', 7950)]
grid=[(F(q),F(i,50000)) for q,i in laws]
GAM=F(11,20)
X0=F(31,100)
X1=F(349,1000)
assert all(max(THIRD,X1)<q<HALF and eps>0 and 2*eps+GAM<=1 for q,eps in grid)
def surcharge(reserve):
    return max([F(0)]+[eps for cutoff,eps in grid if reserve>ONE-cutoff])

def prove(folder,target,trace,active=True,inspect=None):
    start=time.time()
    m=model(folder/'bounds',folder/'proportions',folder/'bands')
    rows=[tuple(map(F,r)) for r in read(folder/'duals')]
    b,p,cuts,B,res=m
    end=len(b);last=b.index(THIRD)
    assert B>=HALF and len(rows)==3000
    assert m.global_anchors and m.anchor_scale==1
    assert (end,last,len(p[end]))==(984,342,10) and b[-1]==F(1,240)
    assert B==F(1750699999999999880109,2747208944194742647900),B
    bands=len(read(folder/'bands'))+1
    assert bands==15 and (folder/'closure').read_text()=='hybrid-uniform\n'
    extra=sum(len(p[j]) for j in range(last+1,end))+bands*len(p[end])
    assert extra==3572
    ix=[i for i,(x,y,*_) in enumerate(rows) if x>=X0 and y<=X1]
    assert ix==list(range(1342,2098)),(ix[0],ix[-1],len(ix))
    print('active rows',len(ix),'minimum tiny fill',B)
    ends=[r[0] for r in rows]+[rows[-1][1]]
    assert ends[0]==0 and ends[-1]==HALF and set(cuts)<=set(ends)
    assert all(x<y==ends[i+1] for i,(x,y,*_) in enumerate(rows))
    assert set(m.tiny_factors)<={(x,y) for x,y,*_ in rows}
    nb=[-x for x in b]
    tables={}
    for j in p:
        den=B if j==end else sum(i*share for i,share in p[j].items())
        ts=sorted((res[i] if j==end else i*b[j-1],share/den) for i,share in p[j].items())
        e=sorted(set(min(a,1-a) for a,z in ts))
        coeff=[]
        for x in [F(-1)]+e:
            c=sum((z for a,z in ts if a<=HALF or a>=1-x),F(0))
            d=sum((z if HALF<a<1-x else -z if a<=x else F(0) for a,z in ts),F(0))
            bump=sum((z*surcharge(a) for a,z in ts if HALF<a<1-x),F(0))
            rebate=F(0)
            if j>last :
                X=sum((z for a,z in ts if a<=x),F(0))
                if X:
                    for y0,rate in grid:
                        Y=sum((z for a,z in ts if x<a<=y0),F(0))
                        rebate=max(rebate,min(rate*X,GAM*Y))
            coeff.append((c,d,bump-rebate))
        tables[j]=e,coeff
    def make(x,y,u,v,w):
        k=bisect_left(nb,-x)
        validate_dual(p,k,k<=last,u,v,w)
        on=active and x>=X0 and y<=X1
        if on:
            assert 0<=GAM<=w and w+max(q for _,q in grid)+(v-u)<=1,(x,w,u,v)
        unit=[(HALF,w)]
        gap=[]
        for j in range(2,end+1):
            if j==k and k<=last:
                unit.append((x,v))
                if b[j]<x:unit.append((b[j],u))
                gap.append((b[j],u))
                continue
            e,cfs=tables[j]
            c,d,extra=cfs[bisect_right(e,x)]
            cost=(c+d*w if d else c)
            if on and extra:cost+=extra
            if j==end:
                assert 0<=cost<=2
                rho=cost*m.factor(x,y)
            else:
                z=(b[j],cost)
                unit.append(z)
                if j>=k:gap.append(z)
        if on:
            unit.extend([(1-z,w+q) for z,q in grid])
        else:apply_anchors(m,x,y,w,unit)
        return rho,unit,gap
    worst=F(0); worstindex=-1; count=0
    with open(trace,'w') as out:
        for t,row in enumerate(rows):
            x,y,u,v,w=row
            rho,unit,gap=make(*row)
            if inspect: inspect(t,row,rho,unit,gap)
            a=price(unit,ONE,rho,incumbent=target)
            g=ONE+price(gap,y,rho,incumbent=target-ONE)
            resu=max(a,g)
            if resu>worst:worst,worstindex=resu,t
            if resu>target:
                count+=1
                if count<=8:print('FAIL',t,str(x),float(a),float(g),float(resu-target))
            out.write(f'{t} {x} {y} {a} {g}\n')
            if t%200==0:print(t,round(time.time()-start,2),count,flush=True)
    print('above',count,'of',len(rows),'largest clipped upper',worst,float(worst),'row',worstindex)
    allowance=additive_bound(m,bands)
    assert allowance==8779
    print('base',allowance,'history',extra,'total',allowance+extra)
    assert count==0
if __name__=='__main__':prove(Path(sys.argv[1]),F(sys.argv[2]),sys.argv[3],True)
