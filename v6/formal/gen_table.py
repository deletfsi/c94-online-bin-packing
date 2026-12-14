from pathlib import Path
from fractions import Fraction as F
from math import lcm
from collections import defaultdict
import sys,re
root=Path(__file__).resolve().parent
folder=root.parent/"certificate"
table=root/"C94"/"CertData.lean"
p=defaultdict(dict)
for row in (folder/'proportions').read_text().splitlines():
    j,i,q=row.split()
    assert int(i) not in p[int(j)]
    p[int(j)][int(i)]=F(q)
lines=[]
for j in range(2,985):
    D=lcm(*(v.denominator for v in p[j].values()))
    assert sum(p[j].values())==1
    vs=[(i,a.numerator,a.denominator,int(D*a)) for i,a in p[j].items()]
    lines += [f"  ({j}, {D}, {vs})"]
s=table.read_text()
for name,vals in [('bL',[F(l.split()[1]) for l in (folder/'bounds').read_text().splitlines()]),('resL',[F(l.split()[1]) for l in (folder/'reserves').read_text().splitlines()]),('cL',[F(1,240)]+list(reversed(list(map(F,(folder/'bands').read_text().splitlines()))))+[F(0)])]:
    data=re.search('def '+name+r' [^\n]+ := (\[.*\])',s)[1]
    assert data==str([(v.numerator,v.denominator) for v in vals])
part=s[:s.index('\n',s.index('def propL'))]
fresh=part+'\n'+',\n'.join(lines)+']\n\nend C94.Cert\n'
if '--write' in sys.argv:table.write_text(fresh)
else:assert s==fresh
print("983 quota vectors and the fixed boundaries, bands, and reserves agree.")
