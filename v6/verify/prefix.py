"""Rational regression tests for the reference executable. No link to Lean is assumed."""
from fractions import Fraction as F
import random
from demo import types, lmax, amax, run, stream, rows, instance, Groups
from pack import Packing
if not __debug__:
    raise RuntimeError('enable assertions')
tiny=F(1,10**12)
for i,lo,hi in [(0,F(1,2),F(91,160)),(1,F(1,3),lmax),(2,F(1,7),amax)]:
    assert not types(lo)[i] and types(lo+tiny)[i] and types(hi)[i] and not types(hi+tiny)[i]
print('PASS 12 endpoint tests')
items=(lmax,amax)*91
for k in range(len(items)+1):
    g=run(items[:k],'V6G')
    h=run(items[:k],'V6H')
    assert g==h and g[1]==k//180 and g[2]==0
print('PASS 183 stopping points for both algorithms, including each incomplete phase')
rng=random.Random(943317)
samples=[F(1),tiny,F(1,2),F(91,160),F(1,3),lmax,F(1,7),amax]+list(rows['V6'])
for seed in range(40):
    s=[rng.choice(samples) if rng.randrange(3) else F(rng.randrange(1,100001),100000) for j in range(250)]
    for mode in ('V6C','V6G','V6H'):
        run(s,mode)
    a=Groups()
    b=Packing(*instance(False))
    for x in s:
        assert a.add(x)==b.add(x)
print('PASS 40 seeded mixed streams of length 250 for C, G, H and 10000 indexed/unindexed comparisons')
for row in rows.values():
    for n in (0,1,2,3,89,90,91,179,180,181):
        for order in ('groups','Hfirst','Hlast','Lfirst','Llast','Afirst'):
            s=stream(row,n,order)
            g=run(s,'V6G')
            h=run(s,'V6H')
            if order in ('groups','Hfirst','Hlast'):
                assert g[1]==n//90
            if order in ('groups','Lfirst','Llast'):
                assert h[2]==n//3
            if order=='Afirst':
                assert h[1:]==(0,0,0,0)
print('PASS 120 adversarial prefixes and boundary lengths for both adapters')
