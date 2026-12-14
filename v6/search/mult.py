gro=ct.CDLL("./grow.so").grow
gro.argtypes=[ct.c_int,ct.c_double,ct.c_void_p,ct.c_void_p,ct.c_double,ct.c_double,ct.c_void_p,ct.c_void_p,ct.c_int,ct.c_int]
gro.restype=None
def more(z,w,u,v,target,l=2,r=825):
    row=T-1
    assert k[row]==2 and Y[row]==0.5 and not on[row]
    charges=np.where(slope[row]==1,0.,1.)+slope[row]*w[row]
    ar=np.zeros(P)
    ar[2:985]=np.add.reduceat(charges*z,first[:-1])
    ar[2]=u[row] # gap, class 2, low
    ans=np.zeros(r-l)
    pa=np.zeros((r-l,P),dtype='i')
    gro(8500,G,bs.ctypes.data,ar.ctypes.data,ar[984]*f[row],target,pa.ctypes.data,ans.ctypes.data,l,r)
    pa[:,985]=pa[:,2]
    pa[:,2]=0
    for i in np.argsort(-ans)[:165]:
        if ans[i]<=target+1e-11: break
        yield 2*T-1,pa[i]
