"""Verify an arbitrary assignment trace then integrate the exact signed score."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import factorial,prod
from pathlib import Path
import hashlib,struct,sys

here=Path(__file__).resolve().parent
p=here.parents[1]/'g23'/'weightedmu'
assert hashlib.sha256((p/'audit.py').read_bytes()).hexdigest()=="8e8ebb15f0d1298f8c86f1a4cfa41c39f15168f224ab437cbb4f7e0e35563211"
sys.path.insert(0,str(p))
sys.path.insert(0,str(here.parent/'opt'))
import audit as a
import bound as correction

N=a.S
assert N==136000000 and a.M==20 and a.Q==4 and a.N==68
A=N*8998//10000
eta=N*2499//100000
left=N*3998//100000
right=N*30834//100000

def verify(hi,b):
    # Independent of the search order. Choose S, then maximize the
    # sum of a submultiset of the two copies under the D ceiling.
    total=sum(hi)
    assert 45*N<=100*b and 100000*b<=57158*N
    assert total+a.Z<=b
    u=(A+N-2*b)//3
    assert u+A-2*b+2*eta>=a.Z
    type1=False
    ranges=[]
    for sel in product((False,True),repeat=len(hi)):
        rest=[x for x,k in zip(hi,sel) if not k]
        r=sum(rest)
        s=total-r
        if 1000*s<=185*N and 1000*r<=405*N:type1=True
        if s>right+eta:continue
        ds={0}
        for p in rest*2:
            ds|={d+p for d in ds if d+p<=u}
        last=min(b,(A+max(ds))//2)-r
        # The interval [w,w+eta] must meet [s,last].
        if s<=last:ranges.append((s-eta,last))
    assert type1
    pos=left
    for l,h in sorted(ranges):
        if l>pos:break
        pos=max(pos,h)
    assert pos>=right,(hi,b,pos)

def directed(marks,unit):
    integrator,_,_=a.make_integrator()
    totals=Counter()
    volume=F(0)
    count=0
    checks=0
    drops=Counter()
    levels=Counter()
    with open('/tmp/levels.bin','rb') as f:
        for y,coeff in marks.items():
            r=len(y)
            mul=prod(factorial(k) for k in Counter(y).values())
            divisor=mul*unit*a.W**r
            volume+=F(abs(coeff)*prod(a.logarithm(i,1)[1] for i in y),divisor)
            cells=20**min(r,3)
            fees=struct.unpack('<%dI'%cells,f.read(4*cells))
            offsets=tuple(20**j for j in range(min(r,3)))
            weights=Counter()
            for idx,cell in enumerate(a.cell_boxes(y)):
                count+=1
                b=fees[idx]
                if not b:
                    assert coeff<0,(y,idx,coeff)
                    drops[r]+=1
                    continue
                levels[b]+=1
                # A cell may rely on one componentwise larger upper
                # endpoint vector, with exactly the same paid level.
                if not any((idx//d)%20<19 and fees[idx+d]==b for d in offsets):
                    verify([q[1]*a.B for q in cell],b)
                    checks+=1
                delta=b-sum(q[1] for q in cell)*a.B
                assert delta>=a.Z
                w=prod(q[3 if coeff>0 else 2] for q in cell)
                weights[delta]+=w
            assert idx+1==cells
            value=sum(integrator(r,t)[int(coeff<0)]*w for t,w in weights.items())
            totals[r]+=F(17*coeff*value,divisor*a.law(r)[0]*a.P*a.STEP)
    assert Path('/tmp/levels.bin').stat().st_size==4*count
    print("cells",count,"direct placements",checks,"dropped by degree",sorted(drops.items()))
    print("retained by level in 1/100000 units",sorted((b*100000//N,c) for b,c in levels.items()))
    assert all(b*100000%N==0 for b in levels)
    print("upper by degree",*(a.dec(totals[r],15) for r in range(6)))
    print("mu <=",a.dec(sum(totals.values()),18),"volume <=",a.dec(volume,15),flush=True)
    return sum(totals.values()),volume

if __name__=="__main__":
    assert __debug__
    nominal,penalty,unit,marks=correction.read(here/"signed.json")
    print("fit parameters only",nominal,penalty)
    mu,volume=directed(marks,unit)
    nu=F(correction.switched(marks,unit),correction.S)
    h=F("3.511")
    assert (2/F(".56986")+F(".00015"))*(1+F("1e-9"))<h
    assert volume<F("3.1")
    print("full price with .00050 allowance",a.dec(mu+h*nu+F(".00050"),18))
