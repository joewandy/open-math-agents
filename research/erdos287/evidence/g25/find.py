"""Bounded search for two disjoint compulsory sites in the surviving arithmetic case."""
import random
from math import gcd, lcm, prod, isqrt
from functools import lru_cache

small = [n for n in range(2, 12000) if all(n%d for d in range(2,isqrt(n)+1))]
def screen(n):
    if n < 2:
        return False
    for i in small[:40]:
        if n%i == 0:
            return n==i
    return all(pow(i,n-1,n)==1 for i in [2,3,5,7])

@lru_cache(None)
def prove(n):
    if n==2:
        return ()
    if not screen(n):
        return None
    t=n-1
    fac=[]
    for i in small:
        if i*i>t:
            break
        while t%i==0:
            t//=i
            fac.append(i)
    if t>1:
        fac.append(t)
    if any(prove(i) is None for i in set(fac)):
        return None
    assert prod(fac)==n-1
    for a in range(2,120):
        if pow(a,n-1,n)==1 and all(gcd(n,pow(a,(n-1)//i,n)-1)==1 for i in set(fac)):
            return a,fac
    return None

def certificate(ns):
    C={}
    def rec(n):
        if n==2 or str(n) in C: return
        a,factors=prove(n)
        for i in factors:
            rec(i)
        C[str(n)]=(a,factors)
    for n in ns:
        rec(n)
    return C

K=73
left=23
other=71
D=lcm(*range(1,K+1))
G=prod(i for i in small if K<2*i<=2*K)
C=sum(D//i for i in range(1,K+1))

def search(limit):
    rng=random.Random(2501)
    hits=[[],[]]
    for rep in range(limit):
        which=rep%2
        skip=(K,other)[which]
        # A prime cofactor in the upper half is present except at skip.
        slots=[i for i in range(left+which,K+1) if i!=skip and
            ((i> K//2 and i in small) or (i==left and which==0) or
             (i in [32,64,49,27,25]) or rng.randrange(100)<(72 if which else 75))]
        t=sum(D//i for i in slots)
        if t%skip:continue
        prime=t//skip
        h=C//prime
        if 4*h**6>=G or prime<=G or prime*K<D//2 or prove(prime) is None:
            continue
        contacts=[(i,j) for i in slots if 38<=i<=54 and i%2==0
                   for j in (-1,1) if prove(i*prime+j) is not None]
        if not contacts: continue
        hits[which].append((prime,slots,contacts))
        for pair in hits[1-which]:
            P,Q=sorted([(prime,slots,contacts),pair],key=lambda x:-x[0])
            p,I,R=P
            q,J,S=Q
            if K in I or K not in J or p<=q or (K-1)*p>K*q or min(J)*q<left*p:
                continue
            if 10*(K*q) < 9*D: continue
            if any(abs(p*i-q*j)<=4 for i in range(1,K+1) for j in range(1,K+1)):
                continue
            return dict(trials=rep+1,k=K,left=left,other=other,p=p,q=q,I=I,J=J,
                        first=R[0],second=S[0],cert=certificate(
                          (p,q,R[0][0]*p+R[0][1],S[0][0]*q+S[0][1])))
    raise RuntimeError([len(xs) for xs in hits])

if __name__=="__main__":
    import json
    print(json.dumps(search(240000),sort_keys=True,separators=(',',':')))
