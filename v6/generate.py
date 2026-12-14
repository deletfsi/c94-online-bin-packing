"""WU C94. Rational pricing data and integer covers. See NOTICE.md for provenance.
The Lean kernel checks feasibility, coverage and budgets without using this code.
"""
import os,sys,re,math,shutil,subprocess,json
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from bisect import bisect_left,bisect_right
from multiprocessing import get_context
from functools import cmp_to_key
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root/'verify'))
from exact import model,read,THIRD,HALF,validate_dual,additive_bound
from temporal import grid,GAM,surcharge
assert __debug__
SCALE=10**18
def f(v):return f'({v.numerator},{v.denominator-1})'
def q(*a):return '⟨'+','.join(str(x) for x in a)+'⟩'
def same(v):return str(v).replace(' ','')
def ceil(v):return -(-v.numerator//v.denominator)
def desc(a,b):
    return b[2]*b[1]*a[0]-a[2]*a[1]*b[0]
def verify(a,n,d,v,stat,st=0):
    stat[1]+=1
    if stat[1]>3000000:raise RuntimeError('Large certificate')
    while st<len(a):
        stat[0]+=1
        x,y,c=a[st]
        st+=1
        u=n*y;z=x*d
        if u*c<=v*z: return True
        for i in range((u-1)//z,0,-1):
            if c*i>v or not verify(a,u-i*z,d*y,v-i*c,stat,st):return False
    return True
def entries(a,D):
    mx=0;o=[]
    for x,y,c in a:
        gain=c-x*D//y
        if gain>mx:
            if o and x*o[-1][1]==y*o[-1][0]:o.pop()
            o.append((x,y,gain));mx=gain
    return sorted(o,key=cmp_to_key(desc))
def bound(data,cap,rho,target,t):
    # Input values rounded upward. Derive the steepest affordable linear envelope.
    data.sort(key=lambda e:e[0])
    a=[(s.numerator,s.denominator,v) for s,v in data]
    n,d=cap.numerator,cap.denominator
    D0=ceil(rho*SCALE)
    if D0*n>d*target:raise ArithmeticError(('sand',t,D0*n//d-target))
    top=target*d//n
    if all(c*y<=x*top for x,y,c in a):return q(top,'[]'),[0,0,0,0]
    keep=[];mx=None
    for x,y,c in a:
        # If the surplus is dominated at D0, it remains dominated for D >= D0.
        p=c*y-D0*x
        if p>0 and (mx is None or p*mx[1]>mx[0]*y):
            if keep and x*keep[-1][1]==y*keep[-1][0]:keep.pop()
            keep.append((x,y,c));mx=(p,y)
    order=sorted(keep,key=cmp_to_key(desc))
    D=top;nodes=0
    def walk(st,n0,d0,remain):
        nonlocal D,nodes
        nodes+=1
        if nodes>3000000:raise RuntimeError(('node limit',t))
        if remain<0 or remain*d0<D0*n0: raise ArithmeticError(('row',t,float(cap),remain,n0,d0,float((D0*n0-remain*d0)/d0)))
        D=min(D,remain*d0//n0)
        while st<len(order):
            x,y,c=order[st];st+=1
            if c*y*n0<=remain*d0*x:return
            u=n0*y;w=d0*x
            for i in range((u-1)//w,0,-1):
                walk(st,u-w*i,d0*y,remain-i*c)
    walk(0,n,d,target-500)
    E=entries(keep,D)
    counts=[0,0]
    assert verify(E,n,d,target-D*n//d-(D*n%d!=0),counts)
    # Independent pointwise check of all original weighted items
    scan=sorted(E,key=lambda a:F(a[0],a[1]));p=mx=0
    for x,y,c in a:
        while p<len(scan) and scan[p][0]*y<=x*scan[p][1]:
            mx=max(mx,scan[p][2]);p+=1
        assert c*y-D*x<=mx*y
    return q(D,same(E)),[len(E),nodes,*counts]
def setup(folder):
    global m,b,p,B,res,tab,rows,ends
    m=model(folder/'bounds',folder/'proportions',folder/'bands')
    b,p,cuts,B,res=m
    rows=[tuple(map(F,r)) for r in read(folder/'duals')]
    assert len(rows)==3000
    ends=[r[0] for r in rows]+[rows[-1][1]]
    assert ends[0]==0 and ends[-1]==HALF and set(cuts)<=set(ends)
    assert all(x<y==ends[i+1] for i,(x,y,*_) in enumerate(rows))
    tab={}
    for j in range(2,985):
        den=B if j==984 else sum(i*a for i,a in p[j].items())
        raw=[(res[i] if j==984 else i*b[j-1],a/den) for i,a in p[j].items()]
        edges=sorted({F(0),HALF}|{min(v,1-v) for v,u in raw})
        seg=[]
        for x,y in zip(edges,edges[1:]):
            c=sum((a for v,a in raw if v<=HALF or v>=1-x),F(0))
            d=sum((a if HALF<v<1-x else -a if v<=x else F(0) for v,a in raw),F(0))
            tip=sum((a*surcharge(v) for v,a in raw if HALF<v<1-x),F(0))
            if j>342:
                A=sum((a for v,a in raw if v<=x),F(0))
                tip-=max(min(r*A,GAM*sum((a for v,a in raw if x<v<=h),F(0))) for h,r in grid)
            v=[c,c+d,c+tip,c+d+tip]
            D=math.lcm(*(a.denominator for a in v))
            vals=[int(a*D) for a in v]
            assert min(vals)>=0 and D>0
            seg.append((y,D,*vals))
        tab[j]=([x[0] for x in seg],seg)
    return additive_bound(m,15)
def column(j):
    ps=[q(f(h),*v) for h,*v in tab[j][1]]
    return q(j,f(b[j] if j<984 else F(0)),'['+','.join(ps)+']')
def calc(t):
    x,y,u,v,w=rows[t]
    k=bisect_left(m.neg_boundaries,-x)
    on=F(31,100)<=x and y<=F(349,1000)
    validate_dual(p,k,k<=342,u,v,w)
    if on: assert GAM<=w and w+max(r for _,r in grid)+(v-u)<=1,(t,x,v-u,w)
    anchor=m.anchor(x,y) if not on else None
    a=anchor[0] if anchor else 0
    code=q(f(x),f(y),f(u),f(v),f(w),f(m.factor(x,y)),k if k<=342 else 0,a,str(on).lower())
    num=w.numerator;den=w.denominator
    whole=[(HALF,ceil(w*SCALE))]
    gap=[]
    if on:whole.extend((1-h,ceil((w+r)*SCALE)) for h,r in grid)
    for j in range(2,985):
        if j==k and j<=342:
            whole.extend([(x,ceil(v*SCALE)),(b[j],ceil(u*SCALE))])
            gap.append((b[j],ceil(u*SCALE)))
            continue
        if j==a:
            g=anchor[1];adj=(1-w)*(g-b[j])
            z=(1-p[j][2]*adj)/(1+p[j][2])
            whole.extend([(b[j],ceil(SCALE*z)),(g,ceil(SCALE*(z+adj)))])
            assert b[j]>=y
            continue
        e,g=tab[j]
        hi,d,l,r,la,ra=g[bisect_right(e,x)]
        if on:l,r=la,ra
        c=l*(den-num)+r*num
        if j==984:
            rho=m.factor(x,y)*F(c,d*den)
            break
        pair=(b[j],-(-c*SCALE//(d*den)))
        whole.append(pair)
        if b[j]<y:gap.append(pair)
    C,A=bound(whole,F(1),rho,target,t)
    G,H=bound(gap,y,rho,target-SCALE,t)
    return code,q(f(y),C,G),A,H
def create_packets(out,rate,workers):
    global target
    target=F(rate)*SCALE
    assert target.denominator==1
    target=int(target)
    with get_context("fork").Pool(workers) as pool:
        got=[]
        for t,result in enumerate(pool.imap(calc,range(3000),chunksize=6)):
            got.append(result)
            if t%250==249:print('processed',t+1,flush=True)
    for x in (2,3):
        print('whole' if x==2 else 'gap','totals',[sum(g[x][j] for g in got) for j in range(4)],
              'maxima',[max((g[x][j],i) for i,g in enumerate(got)) for j in range(4)],flush=True)
    out.write_text(json.dumps(got,separators=(',',':'))+'\\n'.replace('\\n','\n'))
if __name__=='__main__':
    print('Base constant',setup(Path(sys.argv[1])),B,flush=True)
    create_packets(Path(sys.argv[3]),sys.argv[2],int(os.environ.get('JOBS','4')))

