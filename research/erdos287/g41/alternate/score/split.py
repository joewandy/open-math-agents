from fractions import Fraction as Q
from math import prod
from itertools import combinations
from collections import Counter
def parts(n,j=1):
    if not n:yield ()
    for i in range(j,n+1):
        for p in parts(n-i,i):yield (i,)+p
def test(n,p):
    # All sizes in 1/n units. Allow total log size up to 1.000001.
    assert len(p)>=4 and n<=sum(p) and 10**6*sum(p)<=1000001*n
    unit=450*n
    L=474*n
    s=12*n
    x=1000*p[-1]
    g=lambda j:min(unit,max(0,1000*j-s))
    def sums(parts,cap):
        count={0:1};weight={0:0}
        for j in parts:
            for i in sorted(list(count),reverse=True):
                if 1000*(i+j)<=cap:
                    count[i+j]=count.get(i+j,0)-count[i]
                    weight[i+j]=weight.get(i+j,0)-weight[i]-g(j)*count[i]
        return count,weight
    c,w=sums(p,L)
    R=sum(w.values())-unit*sum(c.values())
    delta=1000*sum(p[:-1])-L
    if delta<=0:assert R==0
    h=sum(map(g,p[:-1]))
    c,w=sums(p[:-1],max(0,delta,L-x))
    a=sum(c[i]*(unit-h)+w[i] for i in c if 1000*i<delta)*(-1)**(len(p)-1)
    b=sum(c[i]*(unit-g(p[-1]))-w[i] for i in c if 1000*i<=L-x)
    assert a+b==R
    if x>=L-s:assert b==0
    if len(p)==4:
        assert -s<=R<=398*n
        if x>=L-s and delta>0:
            assert abs(R)<=abs(delta-s)
            if delta>=s:
                assert R==max(0,min(delta-s,1000*p[0]-s,L-s-1000*p[2]))
            else:assert R<=0
        if x<L-s:
            assert R>=0
            if 1000*p[0]<=s:assert R==0
            else:
                formula=3*L-2*s-1000*sum(p)-sum(max(0,L-1000*(u+v)) for u,v in combinations(p,2))
                assert formula==R
    return Q(R,unit)
counts=Counter()
for n in [10,15,20,25,30,32]:
    for p in parts(n):
        if len(p)>=4:
            test(n,p);counts[n]+=1
print('counts',counts,'total',sum(counts.values()))
for n in (100,):
    count=0
    for a in range(1,n//4+1):
        for b in range(a,(n-a)//3+1):
            for c in range(b,(n-a-b)//2+1):
                p=(a,b,c,n-a-b-c)
                q=[10000*i for i in p]
                test(n,p);q[-1]+=1;test(10**6,q)
                count+=1
    print('four parts, each total',count)
for p in [(4,181,290,525),(12,222,252,514),(5,232,241,522),(75,180,219,526),(13,196,266,525),(120,186,220,474),(30,72,436,462),(20,60,460,460),(10,200,330,460),(237,237,237,289),(250,250,250,250)]:
    print(p,test(1000,p))
