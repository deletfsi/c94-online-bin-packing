"""Exact lower witness *for the proxy optimization*, not for online cost."""
from exact import *
import sys
if not __debug__: raise RuntimeError("enable assertions")
folder=Path(__file__).resolve().parents[1]/'certificate'
m=model(folder/'bounds',folder/'proportions',folder/'bands')
b,p,_,B,res=m
def get(i):return list(map(F,read(folder/'duals')[i]))
row=get(2706)
assert row[:2]==[F(9,19),F(91,192)]
rho,whole,gap=weights(m,*row)
def sumproxy(menu,indices,cap,rho):
    lookup={}
    for s,w in menu:lookup[s]=max(lookup.get(s,0),w)
    remain=cap-sum(b[j] for j in indices)
    assert remain>0
    z=sum(lookup[b[j]] for j in indices)
    return remain,z,z+rho*remain
rem,z,r=sumproxy(gap,[342,647,722],row[1],rho)
r+=1
assert r==1+price(gap,row[1],rho)
assert F('1.569455043497')<r<F('1.569455043498')
if '--coefficient' in sys.argv:
    print(r)
    sys.exit()
print('row 2706 gap [342,647,722] remainder',rem,'density',rho)
print('proxy witness',r)
print('outward decimal 1.569455043498')
row=get(1855)
assert row[0]==b[342]==THIRD
rho,whole,_=weights(m,*row)
rem,z,v=sumproxy(whole,[342,342,612,612,709,762,786],ONE,rho)
assert z>r
print('row 1855 legacy proxy, same table [342,342,612,612,709,762,786]')
print('remainder',rem,'without tiny',z,float(z),'with tiny',v,float(v))
