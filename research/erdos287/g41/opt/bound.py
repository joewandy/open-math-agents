"""Integer upper enclosures for one conditional signed score.

The direct calculation assumes a supplied constant sieve level. It does not
certify any allocation of slots to the three lengths, or a transfer to primes.
The switched calculation allows totals between 1 and 1+10^-10.
"""
from array import array
from collections import Counter
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from math import comb, factorial, prod
from itertools import accumulate
from pathlib import Path
import json
import sys

N=68
Q=4
S=10**20
BOUND=10**10


def read(path):
    def unique(pairs):
        d=dict(pairs)
        assert len(d)==len(pairs)
        return d
    src=path.read_bytes()
    print("source",path.name,sha256(src).hexdigest(),flush=True)
    n,q,b,h,cap,unit,d=json.loads(src,parse_float=F,object_pairs_hook=unique)
    assert (n,q)==(N,Q) and type(unit) is int and unit>0
    marks={}
    for key,val in d.items():
        y=tuple(map(int,key.split(","))) if key else ()
        assert ",".join(map(str,y))==key and tuple(sorted(y))==y
        assert len(y)<=5 and all(Q<=i<cap for i in y)
        assert type(val) is int and 0<abs(val)<=3*unit
        marks[y]=val
    assert marks[()]==unit
    print("coefficient counts",sorted(Counter(map(len,marks)).items()))
    return b,h,unit,marks


def up(x,y):
    return -(-x//y)


def dec(x):
    return f"{x//S}.{x%S:020d}"


def multiplicity(y):
    return prod(factorial(k) for k in Counter(y).values())


def full_profiles(r,s,lower=Q):
    if r==1:
        if s>=lower:
            yield (s,)
    else:
        for i in range(lower,s//r+1):
            for y in full_profiles(r-1,s-i,i):
                yield (i,)+y


def switched(marks,unit):
    # Every subset of occurrences is counted. A missing table prefix can only
    # be discarded when no extension has a nonzero coefficient.
    prefixes={y[:k] for y in marks for k in range(len(y)+1)}
    marked={i for y in marks for i in y}
    def score(x):
        acc={():1}
        for i in x:
            if i in marked:
                for y,m in tuple(acc.items()):
                    z=y+(i,)
                    if z in prefixes:
                        acc[z]=acc.get(z,0)+m
        return sum(m*marks.get(y,0) for y,m in acc.items())
    base=extra=0
    seen=[0,0]
    negative=[0,0]
    largest_loss=highest_min=0
    for r in range(2,N//Q+1):
        for j in range(r):
            # Unit cube slice at sum j, with density V/(r-1)!.
            V=sum((-1)**i*comb(r,i)*(j-i)**(r-1) for i in range(j))
            assert V>=0
            orderings=0
            for x in full_profiles(r,N-j):
                ordered=factorial(r)//multiplicity(x)
                orderings+=ordered
                seen[int(j>0)]+=1
                E=-score(x)
                if E<=0:
                    continue
                negative[int(j>0)]+=1
                largest_loss=max(largest_loss,E)
                highest_min=max(highest_min,x[0])
                assert r>=4 and 100*(x[0]+1)<=24*N
                # Symmetric vertex average of prod 1/(x_i+u_i).
                p=[1]
                for a in x:
                    p.append(0)
                    for i in range(len(p)-1,0,-1):
                        p[i]=(a+1)*p[i]+a*p[i-1]
                    p[0]*=a+1
                num=S*E*N*p[j]
                den=unit*multiplicity(x)*comb(r,j)*prod(a*(a+1) for a in x)
                base+=up(num*V,den*factorial(r-1))
                # Slice volume increases by at most N*10^-10. The integrand
                # at the displaced vertices cannot exceed its old average.
                extra+=up(N*num,BOUND*den)
            assert orderings==comb(N-j-r*Q+r-1,r-1) if N-j>=r*Q else orderings==0
    print("full profiles at lower face/interior",seen,"negative",negative)
    print("largest loss in table units",largest_loss,"highest smallest bin",highest_min)
    print("nu(1) upper",dec(base),"variation allowance",dec(extra),"nu(t) upper",dec(base+extra),flush=True)
    return base+extra


# Each long mark interval is split into J equal pieces. Uniform sampling on
# each piece dominates the normalized logarithmic measure there.
J=8
MESH=200000
D=512
P=10**15
W=10**23


def curves():
    # A(s)=s*U(s), B(s)=s*L(s) in scale P.
    stop=11*MESH
    al,ah=(array("q",[2*P])*(stop+1) for _ in range(2))
    bl,bh=(array("q",[0])*(stop+1) for _ in range(2))
    for i in range(2*MESH,stop):
        a=i-MESH
        bl[i+1]=bl[i]+al[a]//(a+1)
        bh[i+1]=bh[i]+up(ah[a+1],a)
        al[i+1]=al[i]+bl[a]//(a+1)
        ah[i+1]=ah[i]+up(bh[a+1],a)
    return ah,bl


@cache
def density(r):
    if r==0:
        return 1,[(0,1)]
    den=factorial(r)*D**r
    # Distribution of a sum of independent uniforms over intervals of width 1/D.
    last=0
    cells=[]
    for k in range(1,r*D+1):
        total=sum((-1)**i*comb(r,i)*max(k-D*i,0)**r for i in range(r+1))
        assert total>=last
        cells.append((k,total-last))
        last=total
    assert last==den
    return den,cells


@cache
def log_mass(i,upper):
    # W times log((i+1)/i), rounded outwards.
    t=F(1,2*i+1)
    a=2*sum(t**k/k for k in range(1,24,2))
    if upper:
        return (W*(a+2*t**25/(25*(1-t*t)))).__ceil__()
    return (W*a).__floor__()


@cache
def volume(y,upper):
    if not y:
        return [1]
    a=volume(y[1:],upper)
    out=[0]*(len(a)+J-1)
    for i in range(J):
        w=log_mass(J*y[0]+i,upper)
        for j,v in enumerate(a):
            out[i+j]+=w*v
    return out


def direct(marks,unit,b):
    assert 0<b*N<11*Q
    for y in marks:
        hi=[i+1 for i in reversed(y)]
        assert not hi or 4*hi[0]<=N
        assert sum(hi)+Q<=N*b
        assert all(t+i<=N*b for t,i in zip(accumulate(hi),hi))
        choices={0}
        for i in hi:
            choices|={a+i for a in choices}
        assert any(1000*a<=185*N and 1000*(sum(hi)-a)<=405*N for a in choices)
    print("mark size, support prefix and initial Type I split checked")
    ah,bl=curves()
    @cache
    def cell(r,m,positive):
        # m is the sum of all sub-bin lower endpoints in units 1/(J*N).
        den,w=density(r)
        start=(J*N*b-m)*D
        num=start.numerator
        divisor=start.denominator
        total=0
        for k,weight in w:
            # Evaluate both normalized prices at the lower endpoint of s.
            idx=((num-k*divisor)*MESH)//(divisor*Q*J*D)
            assert idx>=MESH
            price=up(ah[idx]*MESH,idx) if positive else bl[idx]*MESH//idx
            total+=weight*price
        return up(total,den) if positive else total//den
    score=mass=0
    for y,c in marks.items():
        positive=c>0
        r=len(y)
        assert sum(y)+r+Q<=N*b
        divisor=unit*multiplicity(y)*W**r
        mass+=up(S*abs(c)*sum(volume(y,True)),divisor)
        cost=sum(v*cell(r,J*sum(y)+i,positive) for i,v in enumerate(volume(y,positive)))
        score+=up(S*N*c*cost,Q*P*divisor)
    print("assumed constant level",str(b),"mu upper",dec(score),"absolute volume upper",dec(mass),flush=True)
    return score,mass


if __name__=="__main__":
    assert __debug__
    args=[x for x in sys.argv[1:] if x!="--nu-only"]
    assert len(args)<=1
    b,h,unit,marks=read(Path(args[0]) if args else Path(__file__).with_name("candidate.json"))
    nu=switched(marks,unit)
    if "--nu-only" not in sys.argv:
        mu,vol=direct(marks,unit,b)
        total=mu+(h*nu).__ceil__()
        print("ideal conditional bound",dec(total),"h",str(h))
