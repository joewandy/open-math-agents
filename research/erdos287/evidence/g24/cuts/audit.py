"""Independent rational audit of the core, complete masks, and cuts."""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, isqrt, lcm

assert __debug__
A,M=456597589,1390679554
p,q,r,s,c=65228227,63212707,1043651633,884977897,913195177
D=lcm(*range(1,23))
assert D==232792560
assert (A,M,r,s,c)==(7*p,22*q,16*p+1,14*q-1,14*p-1)
assert all(all(t%i for i in range(2,isqrt(t)+1)) and t**25>M**17
           and gcd(D,t)==1 for t in (p,q,r,s,c))
def mass(items):
    return sum((F(1,n) for n in items),F(0))
def bounds(a,b):
    """Included ends. Lower and upper sums by monotonicity on each block."""
    assert 0<a<=b
    n=min(b+1-a,192)
    h=[a+(b+1-a)*j//n for j in range(n+1)]
    return tuple(sum(F(v-u,(v-1) if j==0 else u) for u,v in zip(h,h[1:])) for j in range(2))
# The largest left segment and the largest right segment already give
# strict upper bounds for every span that misses one of the contacts.
contacts=[s,c,r-1]
assert contacts==sorted(contacts)
head=bounds(A,max(contacts))[1]
tail=bounds(min(contacts)+1,M)[1]
assert head<F(84,100) and tail<F(46,100)
assert 1000*M<=2718*min(contacts) and 1000*max(contacts)<=2718*(A-1)
print("When a pair is missed, full mass is < 84/100 on the left or < 46/100 on the right.")
print("Every unit-capable cut contains the entire interval",s,r)
def selections(t):
    n=list(range((A+t-1)//t,M//t+1))
    assert min(n)>0 and max(n)<=22 and (max(n)+1)*t>M
    assert all(i*t>=A for i in n) and (min(n)-1)*t<A
    # Test reduced rational denominators, not the congruence-generated tables.
    result=[]
    seen=0
    for k in range(len(n)+1):
        for mask in combinations(n,k):
            w=mass(t*i for i in mask)
            if w.denominator%t!=0:
                result.append(frozenset(mask))
            seen+=1
    assert seen==2**len(n)
    print("prime",t,"cofactors",n[0],n[-1],"masks",seen,"pass",len(result))
    return frozenset(t*i for i in n),[frozenset(t*j for j in mask) for mask in result]
data={t:selections(t) for t in (p,q,r,s,c)}
for t in [r,s,c]:
    assert data[t][1]==[frozenset()]
assert [len(data[t][1]) for t in [p,q]]==[2,2]
def projection(tests,keep):
    sites={n:t for t in tests for n in data[t][0]}
    assert len(sites)==sum(len(data[t][0]) for t in tests)
    edges=[(x,sites[x],sites[x+1]) for x in sorted(sites) if x+1 in sites]
    assert all(x in contacts for x,_,_ in edges)
    out=[]
    for tr in product(*(data[t][1] for t in tests)):
        take=frozenset.union(*tr)
        off=set(sites)-take
        if any(n+1 in off for n in off):continue
        state=str(int(A not in off))+str(int(M not in off))
        # All other sites may be filled. A non-retained endpoint is absent.
        assert A in sites and M in sites
        assert state==str(int(A in take))+str(int(M in take))
        out.append(state)
        l=A+int(state[0]=="0")
        b=M-int(state[1]=="0")
        assert all(l<=x<x+1<=b for x,_,_ in edges)
        assert not {l,b}&off and all(l<=n<=b for n in take)
        assert bounds(l,b)[0]-F(len(off),l)>F(11,10)
    assert sorted(out)==keep
    print(tests,"states"," ".join(keep) or "none")
    return edges
projection([p,q],["00","01","10","11"])
projection([p,q,r],["10","11"])
projection([p,q,s],["01","11"])
edges=projection([p,q,r,s],["11"])
assert edges==[(s,s,q),(r-1,p,r)] and len({t for _,a,b in edges for t in (a,b)})==4
assert projection([p,q,r,s,c],[])==[(s,s,q),(c,c,p),(r-1,p,r)]
nonempty=[data[t][1][1] for t in (p,q)]
assert all(mass(S)==F(1,77597520) for S in nonempty)
# The witnesses on opposite sides of one obey all four prime tests.
take=frozenset.union(*nonempty)
off=set().union(*(data[t][0] for t in (p,q,r,s)))-take
extras=take|{x+e for x in off if x%2==0 for e in (1,-1)}
assert A in take and M in take and len(off)==11 and not extras&off
assert all(A<=n<=M for n in extras)
assert bounds(A,M)[0]-F(len(off),A)>F(11,10)
assert bounds((A+1)//2,M//2)[1]/2+F(len(extras),A)<F(57,100)
print("Full-span common masks. Low < 57/100, high > 11/10. Neither is a unit sum.")
for t,lo,hi in [(p,7,21),(q,8,22)]:
    top=sum(D//i for i in range(lo,hi+1))//t
    assert top==4
    assert [i for i in range(lo,hi+1) if D//i%13]==[13]
    assert [a for a in range(1,top+1) if (t*a)%13 in (0,D//13%13)]==[3]
for t,k,where,expected in [(p,7,[7,14,21],(7,21)),(q,11,[11,22],(11,22))]:
    assert [mask for n in range(len(where)+1) for mask in combinations(where,n)
            if sum(D//i for i in mask)%k==3*t%k]==[expected]
print("Reduced-residue proof reproduced. The exact fifth prime forces the missing multiple 14p.")
N=M-A+1
print("Nonempty proper subintervals covered by the implication",N*(N+1)//2-1)
# Cross-check the whole-group deletion rule on one earlier grid with
# genuine lower power digits. The identity is independent of the scale.
B=95
G=lcm(*range(1,15),27,23,29,31,41,67,71,73,89)
W=set(range(17,96))-{19,25,32,37,43,47,49,51,53,57,59,61,64,68,74,79,81,83,86,94}
assert 17 in W and 95 in W and (G*mass(W)).denominator==1
def label(n):
    z=n//gcd(n,G)
    if z==1:return 0
    p=next(j for j in range(2,z+1) if z%j==0)
    while z%p==0:z//=p
    assert z==1
    return p
def blocks(W):
    return {t:{n for n in W if label(n)==t} for t in set(map(label,W)) if t}
groups=blocks(W)
assert set(groups)=={2,5,17,19}
assert all((G*mass(L)).denominator==1 for L in groups.values())
assert all(label(n)==0 or label(n)!=label(n+1) for n in range(17,B))
count=0
for l in range(17,B):
    for b in range(l+1,B+1):
        good={p for p,L in groups.items() if min(L)>=l and max(L)<=b}
        U={n for n in range(l,b+1) if label(n)==0 or (label(n) in good and n in W)}
        assert (G*mass(U)).denominator==1
        failure=any(not {x,x+1}&U for x in range(l,b))
        by_contact=any(label(x) and label(x+1) and
            all(label(n) not in good for n in (x,x+1) if n in W) for x in range(l,b))
        assert failure==by_contact
        count+=1
print("Separate 17 to 95 projection check",count,"intervals with at least two sites.")
print("PASS. The four-prime obstruction concerns selected tests. The fifth prime rules out the exact sum.")
