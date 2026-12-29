"""Independent exact verification of the illustrative contact configuration."""
from math import gcd, lcm
from itertools import product
from hashlib import sha256
import sys
assert __debug__
sys.set_int_max_str_digits(30000)
F=1<<17000
d=1+F*2675*lcm(*range(1,321))
# Reconstruct the other primes from the three neighbouring pairs.
p,mod=divmod(6170*d+1,6171)
assert mod==0
r,mod=divmod(10621*d-1,10620)
assert mod==0
s,mod=divmod(11186*r+1,11187)
assert mod==0
rows=(p,d,r,s)
assert p<d<s<r
L,U=12196*d,12220*d
assert 5**24<<16945 < L < U <= 1<<34000
assert U.bit_length()==L.bit_length()==17490
K=7*U.bit_length()//10
assert K==12243
print("maximum bit length",U.bit_length(),"digits",len(str(L)),len(str(U)),"cap",K)
print("SHA-256 of d written in decimal",sha256(str(d).encode()).hexdigest())
D=lcm(*range(1,K+1))
P=D//lcm(*range(1,K//2+1))
C=sum(D//j for j in range(1,K+1))
core=lcm(*range(6100,12191))
print("LCM on the common cofactor subinterval, bit length",core.bit_length())

def individual(q):
    # Direct test of the earlier, non-joint complement method.
    H=C//q
    R,S=P,C*pow(q,-1,P)%P
    x,y=0,1
    while S:
        if y<0 and H*(S-y*H)<P:
            assert (S*q-y*C)%P==0 and gcd(q,P)==1 and -y>0
            return True
        R,S,x,y=S,R%S,y,x-y*(R//S)
    return False

for i,(q,a) in enumerate(zip(rows,(331,347,59,113),strict=True),1):
    assert 1<q<=F**2 and (q-1)%F==0 and pow(a,(q-1)//2,q)==q-1
    assert pow(1,(q-1)//2,q)!=q-1
    assert core>q and core//6100>q
    assert 12190*q<=L and U<(K+1)*q
    assert 1000*U<=2718*6100*q
    print("row",i,"half-power base",a,"bits",q.bit_length(),"lengths",L//q,U//q,
          "individual complement succeeds",individual(q))
for x,y in [(6171*p,6170*d),(10621*d,10620*r),(11186*r,11187*s)]:
    assert 2<=min(x,y) and max(x,y)<=L and abs(x-y)==1 and 1000*U<=2718*min(x,y)
    assert abs(x+1-y)!=1 and abs(x-1-y)!=1
print("Three exact contacts at both ends of the interval and therefore throughout.")
# No component with a path of length three can pass. Smaller components can.
def assignments(n,edges,shared=True):
    adj=[set() for _ in range(n)]
    for x,y in edges:
        adj[x].add(y)
        adj[y].add(x)
    return ["".join(map(str,t)) for t in product(range(2),repeat=n)
            if all(t[x]+t[y]==1 for x,y in edges) and
            (not shared or all(sum(t[x] for x in a)<=1 for a in adj))]
chain=[(0,1),(1,2),(2,3)]
assert assignments(4,chain)==[]
assert assignments(4,chain,False)==["0101","1010"]
assert all(assignments(4,chain[:i]+chain[i+1:]) for i in range(3))
assert assignments(3,chain[:2])==["010"]
assert assignments(4,[(0,1),(0,2),(0,3)])==["1000"]
assert assignments(4,[(0,1),(2,3)])==["0101","0110","1001","1010"]
print("PASS chain excluded, both alternating choices survive without sharing rule, both separate centres remain possible in Boolean test.")
