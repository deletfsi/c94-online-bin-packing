"""Exact reference experiments on adversarial input orders. Separate from the Lean proof."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
from functools import lru_cache
import heapq,csv,sys
from exact import model,read
from pack import Packing
assert __debug__
ROOT=Path(__file__).resolve().parents[1]
@lru_cache(None)
def instance(old=False):
    c=ROOT/'certificate'
    seed=ROOT/'search'/'start' if old else c
    return model(c/'bounds',seed/'proportions',c/'bands'),[F(z[0]) for z in read(c/'bands')]

class Groups(Packing):
    """Only identical lone states are batched. Resolve ties by creation index."""
    def __init__(self,old=False):
        super().__init__(*instance(old))
        self.idx = defaultdict(list)
    def key(self,c):
        # Declared -> regular can occur on add. Only temporary status enters the predicates.
        return c.cls,c.kind,c.volume,(c.state=='temporary')
    def index(self,c):
        heapq.heappush(self.idx[self.key(c)],(c.bin,c))
    def place(self,c,friend):
        super().place(c,friend)
        if friend is None: self.index(c)
    def promote(self,c,state,volume=None):
        super().promote(c,state,volume)
        self.index(c)
    def choose(self,condition,best=False):
        pick=None
        for key,heap in self.idx.items():
            while heap and (heap[0][0] not in self.single or self.key(heap[0][1])!=key):
                heapq.heappop(heap)
            if heap:
                i,c=heap[0]
                if not condition(c): continue
                if pick is None or (best and c.volume>pick.volume) or (
                    (not best or c.volume==pick.volume) and i<pick.bin):
                    pick=c
        return pick



# H is a large item, L the interval just above 1/3, A just above 1/7.
d=F(1,100000)
lmax=F(1,3)+d
amax=F(1,7)+d
SCHEDULE=('U**P**-*'*3+'U**-Q-*-')*2+'V***'*29
TOKENS={'P':lmax+3*amax,'Q':2*lmax,'U':2*lmax+amax,'V':2*lmax+2*amax}
assert len(SCHEDULE)==180 and sum(SCHEDULE.count(t) for t in TOKENS)==45
rows={
 'V5':tuple(F(1,q)+F(1,149321865) for q in (2,3,7,146,121,115)),
 'V6':tuple(x+F(1,135819600) for x in (F(1,2),F(1,3),F(1,7),F(17,2280),F(17,2220),F(1,115)))}
for row in rows.values():
    assert sum(row)<=1 and row[0]>F(1,2)  # OPT = number of copies
@lru_cache(10000)
def types(x):
    return F(1,2)<x<=F(91,160), F(1,3)<x<=lmax, F(1,7)<x<=amax

def stream(r,n,order):
    h,l,a,b,c,e=r
    if order=='groups': return r*n
    if order=='Hfirst':return (h,)*n+(l,a,b,c,e)*n
    if order=='Hlast':return (l,a,b,c,e)*n+(h,)*n
    if order=='Lfirst':return (l,)*n+(h,a,b,c,e)*n
    if order=='Llast':return (h,a,b,c,e)*n+(l,)*n
    if order=='Afirst':return (a,)*n+(h,l,b,c,e)*n
    raise KeyError(order)
def run(seq,mode):
    core=Groups(mode=='V5C1')
    physical=defaultdict(F)
    k=outer=greedy=ha=0
    target=None
    left=F()
    seen=0
    side=F()
    for x in seq:
        seen+=1
        h,l,a=types(x)
        if a if greedy%2 else h or l:greedy+=1
        if a if ha%2 else h:ha+=1
        if mode=='V6H' and (a if outer%4 else h):
            side+=x
            assert side<=1
            outer+=1
            if outer%4==0:side=F()
            continue
        action='-'
        if mode in ('V6G','V6H') and (a if k%2 else l):
            action=SCHEDULE[k%180]
            k+=1
        if action=='*':
            assert target is not None and x<=left
            binid=target
            left-=x
        elif action=='-':
            binid=core.add(x)[0]
        else:
            target=binid=core.add(TOKENS[action])[0]
            left=TOKENS[action]-x
            assert left>=0
        physical[binid]+=x
        assert physical[binid]<=1
    assert seen==len(seq) and len(physical)==len(core.bins)
    bins=len(physical)+(outer+3)//4
    if mode=='V6H':
        assert greedy//2<=3*(outer//4)+90*(k//180)+91
        assert ha//2<=3*(outer//4)+2
    return bins,k//180,outer//4,greedy//2,ha//2
def examples(n):
    names=('V5C1','V6C','V6G','V6H')
    writer=csv.writer(sys.stdout,lineterminator='\n')
    writer.writerow(['family','OPT','order',*names,'cyclesG','cyclesH','slotsH','mixed_pairs','huge_pairs'])
    for family,r in rows.items():
        for order in ('groups','Hfirst','Hlast','Lfirst','Llast','Afirst'):
            seq=stream(r,n,order)
            out=[run(seq,mode) for mode in names]
            writer.writerow([family,n,order,*[rec[0] for rec in out],out[2][1],*out[3][1:]])
            sys.stdout.flush()
if __name__=='__main__':
    examples(int(sys.argv[1]) if sys.argv[1:] else 9000)
