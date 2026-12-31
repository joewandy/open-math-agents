"""An exact lower bound on the amount eligible for the better product price.
Jensen on the sum slice at 1, with a separate error for varying total.
"""
from pathlib import Path
import sys,hashlib
from fractions import Fraction as F
from math import comb, factorial, prod
from collections import Counter
file=Path("/src/g23/weightednu/verify.py")
assert hashlib.sha256(file.read_bytes()).hexdigest()=="3379ef6367f2937ad6b1e86cad0ebe995055c34a130106d3976ac8942fc2bb71"
sys.path.insert(0,str(file.parent))
from verify import profiles, test_values, load_table, UNIT
bins=(4,8,9,10,11,15)
for a in bins:
    # allow 0.00001 on either endpoint of the normalized prime exponent
    assert F(a,68)-F(1,100000)>F(55,1000)
    assert F(a+1,68)+F(1,100000)<F(24,100)
    assert any(lo<=F(a,68)*10**6-19012 and F(a+1,68)*10**6+8<=hi for lo,hi in
               ((36000,83500),(98500,176500),(187000,241000)))
eval_a=test_values(load_table())
next_rate=0
counts=Counter()
for r in range(2,18):
    for k in range(0,r+1):
        cube=sum((-1)**j*comb(r,j)*(k-j)**(r-1) for j in range(k))
        assert cube>=0
        for x in profiles(r,k):
            e=-eval_a(x)
            if e<=0: continue
            assert r>=4 and 4<=x[0]<=15
            which=next((j for j in x if j in bins),None)
            counts[which]+=1
            if which is None or not cube: continue
            num=68*cube*e*r**r
            den=UNIT*factorial(r-1)*prod(j*r+k for j in x)*prod(factorial(m) for m in Counter(x).values())
            next_rate+=num*10**18//den
assert sum(counts.values())==50271
print("negative profiles by designated bin, None uses old bound",counts)
print("eligible mass at total 1, lower bound scaled by 1e18",next_rate)
print("uniform lower scaled by 1e18 allowing 43e-10",next_rate-4300000000)
