"""Exact reconstruction of both binding proxy patterns. Row labels start at zero."""
from fractions import Fraction as F
from pathlib import Path
from decimal import Decimal, getcontext
import sys
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'verify'))
from exact import read,model,weights,price
if not __debug__:raise RuntimeError('assertions required')
getcontext().prec=30
def dec(x):return Decimal(x.numerator)/x.denominator
def ratrows(path):return [tuple(map(F,r)) for r in read(path)]
def evaluate(m,row,pattern):
    density,unit,gap=weights(m,*row)
    c=F(1)
    w=F(0)
    for j,n in pattern:
        size,profit=unit[j-1]
        assert size==m[0][j]
        c-=n*size
        w+=n*profit
    assert c>0
    return w+density*c,c
def peaks():
    old_pattern=((309,1),(312,1),(612,2),(862,5),(854,5))
    new_pattern=((1,1),(228,1),(866,2),(882,20),(890,1))
    def load(d,trace):
        p=root/d
        m=model(p/'bounds',p/'proportions',p/'bands')
        rows=ratrows(p/'duals')
        result=ratrows(root/'results'/trace)
        assert len(result)==len(rows)==3000
        assert all(a[:2]==b[:2] for a,b in zip(rows,result))
        return m,rows,[r[-1] for r in result]
    m0,rows,pre=load('baseline','song.trace')
    m1,r1,post=load('certificate','maximum.trace')
    assert r1==rows and m0[0]==m1[0]
    assert [j for j in m0[1] if m0[1][j]!=m1[1][j]]==[309,312]
    for j in (309,312):
        assert m1[1][j][2]-m0[1][j][2]==F(1,300000)
    max_pre=max(pre)
    indices=[i for i,x in enumerate(pre) if x==max_pre]
    assert indices==list(range(1769,1784))
    max_post=max(post)
    assert [i for i,x in enumerate(post) if x==max_post]==[1568]
    assert all(x>=y for x,y in zip(pre,post)) and sum(x>y for x,y in zip(pre,post))==26
    for i in indices:
        val,vol=evaluate(m0,rows[i],old_pattern)
        assert vol==F(7,1171200) and val==max_pre
        for j in (309,312):
            for m in (m0,m1):
                assert weights(m,*rows[i])[1][j-1][1]==1/(1+m[1][j][2])
    for m in (m0,m1):
        val,vol=evaluate(m,rows[1568],new_pattern)
        assert val==max_post==pre[1568] and vol==F(1,94320)
    R=F((root/'results'/'maximum.txt').read_text().split()[3])
    assert F(157,100)<max_post==R<F('1.570399602350')<max_pre<F('1.570399837926')
    print("Song, binding rows 1769..1783:",dec(max_pre))
    print("After modification, max on those rows:",dec(max(post[i] for i in indices)))
    print("New maximum, row 1568:",dec(max_post))
    print("26 smaller, 2974 identical, zero larger; rational comparisons passed.")
    print("Lean upper bound:",R,dec(R),"improvement over Song:",dec(max_pre-R))
    print("Exact table improvement:",dec(max_pre-max_post))
    print("B:",m1[3])
if __name__=='__main__':peaks()
