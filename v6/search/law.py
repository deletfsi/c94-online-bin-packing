# diameter-based charges, each negative class has its own internal jump location
breaks=[('49/100',.007),('29/60',.013),('4773/10000',.019),('47/100',.024),('7/15',.027),('11/24',.036),('9/20',.045),('69/160',.065),('41/100',.090),('19/50',.122)]
if os.environ.get('mode',''):
    a=os.environ["mode"]
    pairs=[breaks[int(i)] for i in a]
    breaks=pairs+[pairs[-1]]*(10-len(pairs))
if os.getenv("PRICE"):
    breaks = [(x,float(y)/1.26) for x,y in (w.split(":") for w in os.environ["PRICE"].split(","))];assert len(breaks)==10
cut=np.array([float(F(a)) for a,g in breaks])
strength=float(os.environ.get('sa',1))
rates=np.array([g for a,g in breaks])*strength
gamma=float(os.environ.get("gam",.55))
S[988:]=1-cut
bs=convert(list(b)+[1-F(a) for a,g in breaks])
on=(X>=.31)&(Y<=.349)
ons=np.nonzero(on)[0]

beta[on]=0
vol=np.array(vols,dtype='d')
bigpos=np.zeros(N)
for a,g in zip(cut,rates):bigpos[vol>(1-a)+1.e-11]=g
pcs=np.nonzero((bigpos>0)&high)[0]
adj=bigpos[pcs][None,:]*(~changes[ons[:,None],pcs[None,:]])
Q=np.array([types[l][0] for l in range(N)])
st=first[343-2]
# set backup pricing function for each class
gr0=changes[ons,st:] & (~high[st:])[None,:]
sstart=first[343-2:-1]-st
def sums(z,msk):
    return np.add.reduceat(msk*z[None,st:],sstart,axis=1)
if os.getenv('notiny'):gr0[:,first[984-2]-st:]=False
sa=sums(z0,gr0)
winner=np.zeros_like(sa)
rwin=np.zeros_like(sa)
ywin=np.zeros_like(sa)
for a,g in zip(cut,rates):
    gr1=(~changes[ons,st:]) & (vol[st:]<=a+1.e-11)[None,:]
    sb=sums(z0,gr1)
    va=np.minimum(g*sa,gamma*sb)
    better=va>winner
    rwin[better]=g
    ywin[better]=a
    winner[better]=va[better]
gr1=(~changes[ons,st:]) & (vol[None,st:]<=ywin[:,Q[st:]-343]+1.e-11)
onidx=np.full(T,-1)
onidx[ons]=np.arange(len(ons))
parts=np.nonzero(gr1.any(axis=0))[0]+st
winX=rwin*sa<=gamma*sums(z0,gr1)
def modify(out,z,w,u,v):
    out[:,988:]=0
    out[ons,988:]=w[ons,None]+rates[None,:]
    for h,q in enumerate(pcs):
        out[ons,Q[q]]+=adj[:,h]*z[q]
    out[ons,343:985]-=np.minimum(rwin*sums(z,gr0),gamma*sums(z,gr1))
    out[ons,987]=0
def dweight(t,j,g,co):
    if not on[t] or j not in range(2,985):return
    r=onidx[t]
    for q in indices(j):
        if bigpos[q] and high[q] and not changes[t,q]:co[q]+=bigpos[q]*ref[q]*g
        if j>=343:
            if winX[r,j-343] and gr0[r,q-st]:co[q]-=rwin[r,j-343]*ref[q]*g
            if not winX[r,j-343] and gr1[r,q-st]:co[q]-=gamma*ref[q]*g
