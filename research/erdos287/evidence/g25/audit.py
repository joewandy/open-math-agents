"""Independent checks of the partial system, the exact sum and the extra prime.

Run under the repository's pinned base sandbox with assertions enabled.
No calls to the search, the completion routines or the Lean verifier.
"""
from math import gcd, lcm, prod, isqrt
from fractions import Fraction
from pathlib import Path
from itertools import product
from functools import lru_cache
import json
import os

root=Path(__file__).resolve().parent
assert __debug__ and os.getuid()!=0
data=json.loads((root/"control.json").read_text())
def prime_small(v):
    return 1<v and all(v%i for i in range(2,isqrt(v)+1))
def check_prime_trees(source):
    table={int(k):v for k,v in source.items()}
    @lru_cache(None)
    def verify(n):
        if n==2:
            return True
        a,f=table[n]
        assert n>2 and prod(f)==n-1 and all(2<=t<n and verify(t) for t in f)
        assert pow(a,n-1,n)==1
        assert all(pow(a,(n-1)//t,n)!=1 for t in set(f))
        return True
    for n in table:
        assert verify(n)
    return set(table)|{2}

def read(K):
    D=lcm(*range(1,K+1))
    C=sum(D//i for i in range(1,K+1))
    aux=[i for i in range(K//2+1,K+1) if prime_small(i)]
    return D,C,aux,prod(aux)
def terms(D,J):return sum(D//i for i in J)
def check_quotients(D,K,p,H):
    T=read(K)[2]
    def check(a):
        return all((p*a)%t in [0,(D//t)%t] for t in T)
    return [a for a in range(1,H+1) if check(a)]

print("G24 comparison")
d,c,top,g=read(22)
x,y=65228227,63212707
l=[7,8,10,11,12,13,16,17,19,21]
r=[8,10,11,12,13,14,16,17,19,21,22]
assert top==[13,17,19] and g==4199 and (x-y)%g==0
assert c//y==c//x==13 and 13**3<g
assert terms(d,l)==3*x and terms(d,r)==3*y
assert all(t in l and t in r for t in top) and 14 in r and 14 not in l
print("G",g,"H",13,"a b",3,3,"synchronised",top,"14 differs")

print("G25 exact control")
k,p,q=data["k"],data["p"],data["q"]
assert k==73 and data["left"]==23 and data["other"]==71
assert data["first"]==[44,1] and data["second"]==[42,1]
A,M=23*p,k*q
r,s=44*p+1,42*q+1
z=31*q
e,rem=divmod(z+1,20)
assert rem==0
proven=check_prime_trees(data["cert"])
assert {p,q,r,s}<=proven
assert e in check_prime_trees(json.loads((root/"extra.json").read_text()))
D,C,T,G=read(k)
H=C//q
assert (D,G,H)==(410555180440430163438262940577600,203079283326684719,372)
assert k<q<p and G<q and 4*H**6<G
assert M//p==72 and M//q==73 and M//r==M//s==1
assert A<z<s<r<M
assert min(s-1,r-1)*2718>=M*1000 and max(s,r)*1000<=2718*(A-1)
assert min(z,s-1,r-1)*2718>=M*1000
I,J=data["I"],data["J"]
assert I==sorted(set(I)) and J==sorted(set(J))
assert min(I)==23 and max(I)==72 and min(J)==24 and max(J)==73
assert terms(D,I)==p*73 and terms(D,J)==q*71
assert check_quotients(D,k,p,H)==[73] and check_quotients(D,k,q,H)==[71]
print("trials through first joint hit",data["trials"])
print("p",p,"q",q,"row sizes",len(I),len(J))
print("A",A,"M",M,"D",D)
print("G",G,"H",H,"4 H^6",4*H**6)
print("only positive quotients among 1 through",H,"using every auxiliary prime",73,71)
# Every other nonempty row has the same value by the checked comparison.
# For p the 23,46,69 bits are also fixed. For q the final bit is fixed.
for base,u,a,B in [(p,23,73,I),(q,73,71,J),(q,31,71,J)]:
    slots=list(range(u,k+1,u))
    assert prime_small(u)
    patterns=[bits for bits in product([0,1],repeat=len(slots))
              if (sum(v*(D//j) for j,v in zip(slots,bits))-base*a)%u==0]
    assert patterns==[tuple(int(i in B) for i in slots)]
    print('p' if base==p else 'q','slots',slots,'unique',patterns[0])
assert 23 in I and 73 in J and 31 not in J and 62 in J
# The two tested rows and two singleton primes have exactly two contacts.
labels={}
for b in [p,q,r,s]:
    for j in range((A+b-1)//b,M//b+1):
        assert j*b not in labels
        labels[j*b]=b
edges=sorted((i,i+1) for i in labels if i+1 in labels)
assert edges==[(s-1,s),(r-1,r)]
on={p*i for i in I}|{q*i for i in J}
assert all(i in on or i+1 in on for i,_ in edges)
# A high word covers the entire interval if the other sites are free.
# Its mass exceeds one. A sparse word is unnecessary for the cut argument.
steps=192
split=[A+(M+1-A)*i//steps for i in range(steps+1)]
lower=sum(Fraction(v-u,v-1) for u,v in zip(split,split[1:]))-Fraction(len(labels),A)
assert lower>Fraction(11,10)
assert all(t in on for t in [23*p,q*k,44*p,42*q])
print("four-prime projections",len(labels),"sites and two disjoint pairs")
# All actual primes t > M/2 in contact with either entire row, even in [1,M].
# A failing Fermat equality is an exact compositeness proof.
possible={b*j+t for b in (p,q) for j in range(1,M//b+1) for t in (-1,1)
          if M//2<b*j+t<=M}
tested=sorted(i for i in possible if all(pow(a,i-1,i)==1 for a in (2,3,5,7)))
assert tested==[s,r] and set(tested)<=proven
print("prime neighbours above M/2",len(tested),"out of",len(possible),"locations",tested)

S=list(map(int,(root/"list.txt").read_text().splitlines()))
assert len(S)==354 and S==sorted(set(S)) and min(S)==2 and max(S)==M
assert sum(Fraction(1,n) for n in S)==1
# Second calculation via one common denominator for the whole list.
common=lcm(*S)
assert sum(common//n for n in S)==common
assert [n//p for n in S if n%p==0]==I
assert [n//q for n in S if n%q==0]==J
assert all(t-1 in S and t not in S and t+1 in S for t in tested)
assert 23*p in S and 73*q in S and any(y-x>=3 for x,y in zip(S,S[1:]))
print("exact sum 1 in two computations. Distinct terms",len(S),"minimum",min(S),"maximum",max(S))
print("both neighbours of both singleton primes selected. A is not the minimum of this exact list")
# A signed relation in the automatic range, displayed using the actual two quotients.
a,b=73,71
assert (a*a*b*p-b*b*a*q)%G==0
assert a*a*b<=isqrt(G) and b*b*a<=isqrt(G)
assert k in T and b in T and (p-q)%G
assert (p+q)%G!=0 and G<(isqrt(G)+1)**2 and 2*isqrt(G)*H**3<G
assert 73**2*71%73==0 and (73*71**2)*a==(73**2*71)*b
print("a surviving short relation u v",a*a*b,b*b*a,"K divides u")
# The added fifth prime. It excludes the forced second site on
# the entire range through 74q-1 by size. The first is excluded even
# if the q-row is allowed to change its mask or become empty.
Hmax=74*q-1
assert M//e==47 and Hmax//e==47 and 47*lcm(*range(1,48))<e
assert Hmax*1000<=2718*(z+1) and z+1==20*e
assert z not in S and z+1 not in S
print("extra prime",e,"multiples through M",M//e)
print("forced holes",z,z+1,"through",Hmax)
print("PASS. No global gap claim for the witness. The two omissions alone defeat every possible list at M.")

print("Scale check, endpoints only, no new continuous range")
K=18013
assert prime_small(K)
D=lcm(*range(1,K+1))
# Recompute D by multiplying maximal prime powers from a separate sieve.
sieve=bytearray([1])*(K+1)
ps=[]
L=1
for i in range(2,K+1):
    if not sieve[i]:continue
    ps.append(i)
    for j in range(i*i,K+1,i):
        sieve[j]=0
    z=i
    while z<=K//i:
        z*=i
    L*=z
assert L==D and (D//K)%K and D%K==0
upper=[v for v in ps if 2*v>K]
T=upper[:20]
G=prod(T)
n=D//(K**2)
H=K**3
assert len(T)==20 and all(prime_small(t) and K<2*t<2*K for t in T)
assert G>4*H**6 and G<n and n>K**500
assert (K*n).bit_length()==25990 and (2*K*n).bit_length()==25991
print("K",K,"numbers of upper-half primes including K",len(upper))
print("20 chosen auxiliary primes",*T)
print("G bits",G.bit_length(),"n bits",n.bit_length(),"bits of Kn and 2Kn", (K*n).bit_length(), (2*K*n).bit_length())
d=1+2675*(1<<17000)*lcm(*range(1,321))
assert 12220*d<K*n and (2*n*K)<(1<<34000)
assert K<=7*(K*n).bit_length()//10
assert n>12*K**23*(1+3*(1+isqrt(2*K*n)))
assert (7*(2*K*n).bit_length()//10*2**((2*K*n).bit_length()//20))**6<2*n*K
print("PASS. Direct integer comparisons at K = 18013, including the older height and dilation thresholds.")
