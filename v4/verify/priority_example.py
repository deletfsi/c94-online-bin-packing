"""Counterfactual: change only the choice between fitting non-temporary negatives."""
from pack import machine,F,Packing
class First(Packing):
    def ordinary(self,s,j):
        self.nth=0
        self.trial=True
        try: return super().ordinary(s,j)
        finally: self.trial=False
    def choose(self,condition,best=False):
        # Only ordinary creation can use this change. Its first query on a positive
        # is the non-temporary tier. A negative's first query already uses first-fit.
        if getattr(self,"trial",False):
            self.nth+=1
            if self.nth==1:best=False
        return super().choose(condition,best)
def run():
    new=machine()
    old=First(new.m,new.bands[:-1])
    seq=[F(81,640)]*3+[F(81,320)]*2+[F(7,10)]*2
    print("sizes",*[str(s) for s in seq])
    for tag,sim,want in [('first',old,4),('largest',new,3)]:
        bins=[]
        for s in seq:
            b,j=sim.add(s)
            bins.append(b+1)
        print(tag,bins,'count',len(sim.bins))
        assert len(sim.bins)==want
    assert 2<sum(seq)<=3
if __name__=='__main__':run()
