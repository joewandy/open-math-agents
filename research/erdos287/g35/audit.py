"""Check the proposed G35 cell levels by a separate union-of-intervals proof.
For comparison, compute both signed prices with the pinned directed integrator.
"""
from pathlib import Path
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import factorial,prod
from functools import cache
import hashlib,struct,sys
d=Path("/src/g23/weightedmu")
assert hashlib.sha256((d/"audit.py").read_bytes()).hexdigest()=="8e8ebb15f0d1298f8c86f1a4cfa41c39f15168f224ab437cbb4f7e0e35563211"
sys.path.insert(0,str(d))
import audit as a
N=a.S
Z=a.Z
A=N*9236//10000
E=N*19152875//10000000
assert (A,E)==(a.ALPHA,a.EPS)
@cache
def placements(r):
    return [tuple(tuple(i for i,x in enumerate(colors) if x==c) for c in range(3))
            for colors in product(range(3),repeat=r)]
def check(lo,hi,b):
    assert 45*N<=100*b<=59*N and sum(hi)+Z<=b
    u=min((A+N-2*b)//3,(256*E-624*b)//551)
    t=u+A-2*b
    assert t>=0
    intervals=[]
    type1=False
    for s,d,f in placements(len(lo)):
        y=sum(hi[i] for i in s)
        if 1000*y<=185*N and 1000*(sum(hi)-y)<=405*N:type1=True
        x=sum(hi[i] for i in d)
        if x>u:continue
        v=sum(hi[i] for i in f)
        end=min(A-b-v,b-v-x)
        if end<y:continue
        if t>=Z or sum(lo[i] for i in d)>=u-t:
            intervals.append((y,end))
        else:
            h=min(end,t+sum(lo[i] for i in s))
            l=max(y,A-b-t-sum(lo[i] for i in f))
            if h>=y:intervals.append((y,h))
            if l<=end:intervals.append((l,end))
    assert type1
    z=0
    for lhs,rhs in sorted(intervals):
        if lhs>z:break
        z=max(z,rhs)
    assert 3*z>=N,(lo,hi,b,z)
def main():
    integrate,_,_=a.make_integrator()
    score=[Counter(),Counter()]
    gains=Counter()
    dropped=Counter()
    count=0
    with open('/tmp/b.bin','rb') as f:
        for row,c in a.read_table().items():
            r=len(row)
            m=prod(factorial(k) for k in Counter(row).values())
            denom=a.law(r)[0]*a.P*a.STEP*m*10**6*a.W**r
            weights=[Counter(),Counter()]
            for cell in a.cell_boxes(row):
                count+=1
                lo,hi,left,right,_=zip(*cell) if cell else ((),(),(),(),())
                old,_,_=a.level(lo,hi)
                new=struct.unpack('<I',f.read(4))[0]
                assert new>=old
                if new!=old:
                    gains[r]+=1
                    check(tuple(i*a.B for i in lo),tuple(i*a.B for i in hi),new)
                w=prod(right if c>0 else left)
                for j,b in enumerate((old,new)):
                    if not b:
                        assert c<0
                        dropped[j]+=1
                        continue
                    x=b-a.B*sum(hi)
                    assert x>=Z
                    weights[j][x]+=w
            for j in range(2):
                term=sum(integrate(r,x)[int(c<0)]*w for x,w in weights[j].items())
                score[j][r]+=F(17*c*term,denom)
    assert f.closed
    assert count==3279081 and Path('/tmp/b.bin').stat().st_size==4*count
    print("cells checked",count,"raised by degree",sorted(gains.items()),"dropped",dropped)
    for j in (0,1):
        print("old" if j==0 else "new","by degree",*(a.dec(score[j][r],12) for r in range(6)))
        print("upper",a.dec(sum(score[j].values()),18))
    assert a.dec(sum(score[0].values()),18)=="3.264671040536403091"
    assert sum(score[1].values())<F("3.26354")
if __name__=="__main__":main()
