"""Exact completion of the two isolated pairs. Does not impose all gaps."""
from math import gcd,lcm,prod
from fractions import Fraction as F
import json
from pathlib import Path

B=Path(__file__).resolve().parent
w=json.loads((B/"control.json").read_text())
k,p,q=w["k"],w["p"],w["q"]
D=lcm(*range(1,k+1))
A,M=23*p,73*q

def binary(wt):
    """Express wt/D by small inverse divisors when D/2 <= wt < D."""
    assert D//2<=wt<D
    odd=[27,25,49,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]
    assert D==64*prod(odd) and len(odd)<32
    out=[]
    for r in odd:
        a=(wt*pow(D//(64*r),-1,r))%r
        for i in range(7):
            if (a>>i)&1:
                out.append(r*(64>>i))
    rem=wt-sum(D//i for i in out)
    assert rem>=0 and rem%(D//64)==0
    u=rem//(D//64)
    assert 0<=u<64
    out.extend(64>>i for i in range(6) if (u>>i)&1)
    assert len(set(out))==len(out) and all(2<=i<=73*64 and D%i==0 for i in out)
    assert sum(D//i for i in out)==wt
    return sorted(out)

def flank(n,b,r):
    h=n//(b*r)
    assert b*r*h==n and D%b==0 and gcd(h,r)==1
    def choose(a,m):
        return D//2+(-D//b*pow(a,-1,m)-D//2)%m
    X,Y=choose(r,h),choose(h,r)
    cost,rem=divmod(D//b+X*r+Y*h,h*r)
    assert rem==0
    group=[n]+[h*d for d in binary(X)]+[r*d for d in binary(Y)]
    assert sum(F(1,i) for i in group)==F(cost,D)
    return group,cost

def build():
    sites=[j*p for j in w["I"]]+[j*q for j in w["J"]]
    assert sum(F(1,i) for i in sites)==F(144,D)
    unused=D-144
    for n,b,r in [(44*p+2,30,64919),(42*q+2,20,60647)]:
        group,c=flank(n,b,r)
        unused-=c
        sites+=group
    sites+=binary(unused)
    assert len(set(sites))==len(sites) and min(sites)>1 and max(sites)==M
    assert sum(F(1,i) for i in sites)==1
    return sorted(sites)

if __name__=="__main__":
    print(*build(),sep="\n")
