from fractions import Fraction as Q
from math import prod
from itertools import combinations
from collections import Counter
def parts(n,j=1):
    if not n:yield ()
    for i in range(j,n+1):
        for p in parts(n-i,i):yield (i,)+p
def test(n,p):
    # Logs have units of 1/n here. Scores multiplied by 450n.
    unit=450*n
    def g(x):return min(unit,max(0,1000*x-12*n))
    def short(x):return 1000*x<=474*n
    score=0
    if len(p)==1:score=unit
    if len(p)==2 or (len(p)==3 and not short(n-p[-1])):
        score=max(0,unit-sum(unit-g(i) for i in p))
    # Independent subset expansion of the two coefficient sums
    count={0:1};weighted={0:0}
    for i in p:
        for j in sorted(list(count),reverse=True):
            if short(j+i):
                count[j+i]=count.get(j+i,0)-count[j]
                weighted[j+i]=weighted.get(j+i,0)-weighted[j]-g(i)*count[j]
    W=unit*sum(count.values())-sum(weighted.values())
    R=-W if len(p)>=4 and 1000*p[-1]<=526*n else 0
    assert score==W+R
    if len(p)==3:
        a,b,c=p
        formula=max(0,min(1000*a-12*n,64*n,526*n-1000*c))
        assert score==formula
    if R and 1000*p[0]<=12*n:
        assert any(474*n-1000*p[0]<1000*sum(q)<=474*n and sum(g(i) for i in q)!=unit for j in range(2,len(p)) for q in combinations(p[1:],j))
    return bool(R)
for n in [10,15,20,25,30,32]:
    hits=Counter(test(n,p) for p in parts(n))
    print(n,sum(hits.values()),'nonzero remainder',hits[True])
# Selection and cofactor boundaries exactly at the true clip scale.
for p in [(12,222,252,514),(5,232,241,522),(12,462,526),(13,462,525),(474,526),(237,237,237,289),(240,240,240,280),(150,150,150,150,400),(4,181,290,525),(3,5,180,291,521)]:
    assert sum(p)==1000
    print(p,test(1000,p))
