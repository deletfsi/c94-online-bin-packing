"""Independent exact check of the seven piecewise lower bounds for V6-G.
Only the family (three UP blocks + one UQ block)^b followed by V^c is explored.
The actual row hypotheses, prices, action schedule and interrupted cycles are verified in Lean.
"""
from fractions import Fraction as F
import sys
if not __debug__: raise RuntimeError("enable assertions")
weights = [F(v) for v in ('0','.3193','.259','.259','.49','.77','0')]
def residuals(b,c):
    assert b>=0 and c>=0 and b+c>0
    used = 13*b+2*c
    huge = 8*b+c
    cheap = (huge,8*b,8*b,4*b,0,0,0)
    for k,m in enumerate(weights):
        # The residual is affine on each interval in the weight variable.
        def val(w):
            l=F('.147')+F('.4264')*w if k<6 else F('.4264')
            a=(F('.0986') if k<5 else 0)+F('.1254')*(w if k<2 else 1)
            return used*(l+a)-huge+cheap[k]*(1-w)
        yield min(val(m),val(F(1)))
def scan(budget):
    best=(F(-10000),0,0)
    for b in range(budget//16+1):
        for c in range((budget-16*b)//2+1):
            if not b+c:continue
            gain=min(residuals(b,c))/(16*b+2*c)
            if gain>best[0]:best=gain,b,c
    return best
if __name__=='__main__':
    checked=list(residuals(2,29))
    assert min(checked)==F('1.32153816') and min(checked)==F(16519227,12500000)
    print('V6-G, b=2, c=29, rational residuals by price window')
    for i,q in enumerate(checked):print(i,q,float(q))
    n=int(sys.argv[1]) if sys.argv[1:] else 90
    g,b,c=scan(n)
    print('Limited search, maximum of',n,'pairs. Best yield',g,float(g),'b',b,'c',c)
