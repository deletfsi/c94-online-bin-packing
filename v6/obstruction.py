"""Search for a concrete offline bin with a high positive-container charge.
Integer relaxations are used only as a heuristic. The final family is certified in Lean.
"""
from fractions import Fraction as F
from pathlib import Path
import sys,math,json
sys.path.insert(0,'verify')
from exact import model
def run(cert):
 m=model(cert/'bounds',cert/'proportions',cert/'bands')
 b,p,cuts,B,res=m
 def money(j):
  if j==1:return F(1)
  if j<=342:return p[j][2]/(1+p[j][2])
  return sum(a for i,a in p[j].items() if i*b[j-1]>F(1,2))/sum(i*a for i,a in p[j].items())
 scale=10**18
 orig=[342,640,694,902]
 def value(a):return sum((money(j) for j in a),F(1))
 bestj=orig
 best=sum(int(scale*money(j)) for j in orig)
 print('Old pattern',float(value(orig)),[str(money(j)) for j in orig])
 lengths=math.lcm(*[a.denominator for a in b[1:]])
 A=sorted([(int(b[j]*lengths),int(scale*money(j)),j) for j in range(3,984)], key=lambda r:F(r[1],r[0]),reverse=True)
 nodes=0
 def go(first,r,v,prefix):
  nonlocal bestj,best,nodes
  nodes+=1
  for k in range(first,len(A)):
   s,c,j=A[k]
   if c*r<=(best-v)*s:return
   if s>r:continue
   if v+c>best:
    best=v+c;bestj=prefix+[j]
    print(nodes,'raise',bestj,float(value(bestj)),flush=True)
   go(k,r-s,v+c,prefix+[j])
 go(0,lengths//2-1,0,[])
 a=[1]+bestj
 r=value(bestj)
 h=1-sum(b[j] for j in a)
 print('Searched',nodes,'classes',a,'sizes',[str(b[j]) for j in a],'space',h)
 print('mass',r,'floor at 18 digits',r*scale//1,'distance',float(F(1569206000001,1000000000000)-r))
 return a,r,money,b
if __name__=='__main__':run(Path(sys.argv[1]) if sys.argv[1:] else Path('certificate'))
