"""Decompose just the expensive last parcel. All terminals use Lean kernel reduction.
The original definition and numerical predicate stay intact. Run from project root.
"""
import re,ast
from pathlib import Path
from functools import lru_cache
from itertools import count
def run(src, out, limit=16500):
 text=src.read_text().split('theorem Part77_ok')[0].split('-- Composition of the two cases.')[0]
 row=text.split('def Part77 : List Parcel := [')[1].strip()[:-1]
 y,whole,gap=ast.literal_eval(row.replace('⟨','(').replace('⟩',')'))
 D,E=whole
 T=1569206000001*10**6
 S=10**18
 assert y==(1,1) and E[0]==(1,2,S-D//2) and D%2==0 and gap==(D,E[1:])
 pre=['-- Composition of the two cases.',r"""private theorem pass2 {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha,hb];rfl
private theorem passBound (b : Bound) (n d e : ℕ)
    (lhs : (Nat.ble (b.density*n + e*scale*d) (numerator*d) &&
      b.options.all (fun a => Nat.ble 1 a.1 && Nat.ble 1 a.2.1) &&
      checkDescInt b.options) = true)
    (rhs : bnbGoInt b.options n d (budget b n d e) = true) :
    b.ok n d e = true := pass2 lhs rhs

private theorem passSingleton (p : Parcel)
    (hw : p.whole.ok 1 1 0 = true)
    (hg : p.gap.ok p.y.1 (p.y.2+1) 1 = true) : [p].all Parcel.ok = true := by
  simpa only [List.all_cons,List.all_nil,Bool.and_true,Parcel.ok,Bool.and_eq_true] using And.intro hw hg
"""]
 for k in [0,1,2,3,4,5,6,7]:
  h=[f'    (h{i} : bnbGoInt es (n*y-{i}*(x*d)) (d*y) (b-{i}*c) = true)' for i in range(1,k+1)]
  h+=[f'    (hc : Nat.ble ({k}*c) b = true)'] if k else []
  h+=['    (h0 : bnbGoInt es n d b = true)']
  if k:
   h+=['    (hz : Nat.ble (n*y) (x*d) = false)',f'    (hk : (n*y-1)/(x*d) = {k})']
  else:h+=['    (hz : Nat.ble (n*y) (x*d) = true)']
  code='\n'.join(h)
  body='  rw [bnbGoInt]; simp only [hp,hz'+(', hk' if k else '')+']\n'
  if k:
   body+=f'  have hle : {k}*c ≤ b := Nat.ble_eq.mp hc\n'
   for i in range(1,k+1):body+=f'  have hc{i} : Nat.ble ({i}*c) b = true := Nat.ble_eq.mpr (by omega)\n'
   body+='  simp only [one_mul] at h1 hc1\n  simp ['+('bnbLoop,' if k>1 else '')+'h0,'+','.join(f'h{i},hc{i}' for i in range(1,k+1))+']'
  else:body+='  exact h0'
  pre.append(f'''private theorem next{k} (n d b x y c : ℕ) (es : List Entry)
    (hp : Nat.ble (n*y*c) (b*(x*d)) = false)
{code} :
    bnbGoInt ((x,y,c)::es) n d b = true := by
{body}
''')
 @lru_cache(None)
 def node(i,n,d,b):
  if i==len(E):return 0,[]
  x,y,c=E[i]
  if n*y*c<=b*x*d:return 1,[]
  k=(n*y-1)//(d*x)
  assert k*c<=b
  ch=[(i+1,n*y-a*x*d,d*y,b-a*c) for a in range(1,k+1)]+[(i+1,n,d,b)]
  return 1+sum(node(*z)[0] for z in ch),ch
 nodes=[];tails={};branches=set();refs={}
 def visit(i,n,d,b):
  key=(i,n,d,b)
  if key in refs:return refs[key]
  N,ch=node(*key)
  if N<=limit:proof='by decide +kernel'
  else:
   k=len(ch)-1;branches.add(k)
   x,y,c=E[i]
   names=[visit(*z) for z in ch]
   proof=f'next{k} {n} {d} {b} {x} {y} {c} last{i+1} rfl '+' '.join(names[:-1])+(' rfl ' if k else '')+names[-1]+' rfl'+(' rfl' if k else '')
  name=f'joint{len(nodes)}'
  tails[i]=True
  nodes.append(f'private theorem {name} : bnbGoInt last{i} {n} {d} {b} = true := {proof}')
  refs[key]=name
  return name
 w=visit(0,1,1,T-D);g=visit(1,1,2,T-S-D//2)
 assert max(branches)<=7
 m=max(tails)
 names=[f'private def last{m} : List Entry := '+str(E[m:]).replace(' ','')]
 for i in reversed(range(m)):names.append(f'private def last{i} : List Entry := {E[i]} :: last{i+1}')
 end=f'''theorem Part77_ok : Part77.all Parcel.ok = true := by
  apply passSingleton
  · exact passBound _ _ _ _ (by decide +kernel) {w}
  · exact passBound _ _ _ _ (by decide +kernel) {g}
end C94.Temporal.Reduced
'''
 print('checkpoints',len(nodes),'fanout',branches,'whole',w,'gap',g)
 out.write_text(text+'\n'.join(pre[:2]+[pre[2+k] for k in sorted(branches)]+names+nodes+[end]))
if __name__=='__main__':
 p=Path('formal/C94/Part77.lean')
 run(p,p)

