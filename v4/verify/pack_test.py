"""Stream tests for reference code, independent of the asymptotic proof."""
from fractions import Fraction as F
from random import Random
from pack import machine
def check(seq):
    x=machine()
    recorded=[]
    for s in seq:
        b,j=x.add(s)
        if b==len(recorded):recorded.append([])
        recorded[b].append(s)
        if j==x.end: assert 0<s<=x.b[-1]
        else: assert x.b[j]<s<=x.b[j-1]
        assert len(recorded)==len(x.bins)
    for stored,bin_ in zip(recorded,x.bins):
        assert len(bin_)<=2
        assert len(stored)==sum(c.count for c in bin_)
        assert sum(stored)==sum(c.load for c in bin_)<=sum(c.volume for c in bin_)<=1
        if len(bin_)==2: assert (bin_[0].volume>F(1,2))!=(bin_[1].volume>F(1,2))
    g=max([F(0)]+[1-c.volume for c in x.single.values() if c.volume>F(1,2)])
    h=min([F(1,2)]+[c.volume for c in x.single.values() if c.volume<=F(1,2)])
    assert g<h
    print(len(seq),'items',len(x.bins),'bins, physical checks passed')
if __name__=='__main__':
    if not __debug__: raise RuntimeError('enable assertions')
    a=machine()
    rng=Random(94)
    ends=a.b+a.bands
    check([])
    check(ends+[(u+v)/2 for u,v in zip(a.b,a.b[1:])])
    check([F(6433,19200)+F(1,40000)]*1100+[F(643,1920)+F(1,40000)]*1100+[F(1,9)]*300)
    check([F(rng.randint(1,10000),10000) for _ in range(2000)])
