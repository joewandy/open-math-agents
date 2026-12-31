"""Check whether the independent transfer changes an original signed profile."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
from pathlib import Path
from collections import Counter
from math import prod, factorial, comb
import json
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from estimate.model import calculate


def profiles():
    raw=Path("/src/g23/weighted/w1900.json").read_bytes()
    assert sha256(raw).hexdigest()=="c671dc5a417477952c29fd991447435c612fba68aa9cbaaf1d5081e74be92fa5"
    n,b,m,h,table=json.loads(raw)
    assert (n,b,m,h)==(68,4,20,3610)
    tab={tuple(map(int,k.split(","))):v for k,v in table.items()}
    allowed=[j for j in range(5,69) if j not in (8,9,10,11,15)]
    for r in range(4,9):
        for j in combinations_with_replacement(allowed,r-1):
            if not 0<68-14-sum(j)<r:
                continue
            x=tuple(sorted((*j,14)))
            parts=[tab.get(z,0) for n in range(1,min(5,r)+1) for z in combinations(x,n)]
            value=10**6+sum(parts)
            if value < 0:
                yield x, value, parts


x,v,p=next(profiles())
r=len(x)
k=68-sum(x)
assert 0<k<r and 14 in x
exponents=[(a+Q(k,r))/68 for a in x]
assert sum(exponents)==1 and all(a<68*y<a+1 for a,y in zip(x,exponents,strict=True))
volume=Q(sum((-1)**j*comb(r,j)*(k-j)**(r-1) for j in range(k)),factorial(r-1))
mass=Q(-68*v,10**6)*volume/prod(68*y for y in exponents)/prod(factorial(m) for m in Counter(x).values())
assert mass>0
print("negative original profile",x,"signed millionths",v,"nonzero signed parts",sorted(a for a in p if a))
print("interior slice",list(map(str,exponents)),"slice volume",volume,"Jensen contribution at 1 >=",mass)
print("decrease in reversed price on this profile in the model",2/Q(".553")-2/Q(".5596"))
kappa=Q(1399,1400)
lo=Q(14,68)-Q(".000012")-Q(".019")
hi=Q(15,68)+Q(".000008")
assert Q(".1765") < lo < Q(".187")
assert Q(".187")*kappa < lo < hi < Q(".241")*kappa
assert Q(".560")*kappa==Q(".5596")
assert Q(".255668")*kappa+Q(".000001")<=Q(".255668")
print("W endpoints",lo,hi,"scaled",lo/kappa,hi/kappa)
for case in json.loads(Path(__file__).with_name("challenge-inputs.json").read_text(encoding="utf-8-sig"))[1:3]:
    result=calculate(case["input"])
    assert result["status"]=="checked"
    print("checked",case["name"],len(result["bounds"]))
print("The packing transfer is conditional on the G35 cover. This calculation concerns continuous profiles.")
