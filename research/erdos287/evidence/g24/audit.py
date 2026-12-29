"""Independent integer checks. No search code and no Lean are called here."""
from math import isqrt, gcd, lcm
from hashlib import sha256
from pathlib import Path

import sys, re

assert __debug__
sys.set_int_max_str_digits(60000)
here=Path(__file__).resolve().parent
lean=here.parents[1]/"lean"

def table(k):
    # Prime powers, independently of the lcm recursion in the generator.
    primes=[r for r in range(2,k+1) if all(r%j for j in range(2,isqrt(r)+1))]
    D=E=1
    for r in primes:
        d=r
        while d<=k:
            D*=r
            if d<=k//2:
                E*=r
            d*=r
    assert all(not D%j for j in range(1,k+1))
    assert all(not E%j for j in range(1,k//2+1))
    P=D//E
    C=sum(D//j for j in range(k,0,-1))
    return D,E,P,C

def relation(p,k,tbl,u,v):
    D,E,P,C=tbl
    H=C//p
    # Verify by exact divisions and congruences.
    assert D==P*E and 0<P<p and gcd(p,P)==1
    assert u>0 and v>0 and u*(C%P)%P==(-v*p)%P
    assert 0<H*(H*u+v)<P
    assert p*H<=C<p*(H+1) and (u*C+(v+1)*p)%P!=0
    print("K",k,"base bits",p.bit_length(),"H bits",H.bit_length(),
          "P bits",P.bit_length(),"ceiling percent",(100*H*(H*u+v)+P-1)//P)

def first():
    text=(lean/"Day27End.lean").read_text()
    A=int(re.search(r'def coefficient : ℕ :=\s*(\d+)',text).group(1))
    p=1+A*2**16536
    q=(5396*p-1)//5395
    X=1053741*2**16970//1000000
    assert 5396*p==5395*q+1<=X and len(str(X))==5109
    assert X//p==11800 and X//q==11798
    for n,a in [(p,257),(q,83)]:
        assert (n-1)%2**16536==0 and n<(2**16536)**2
        # On reduction modulo each prime factor, the order has the
        # full 2-part of n-1. Hence that factor is greater than sqrt(n).
        assert pow(a,(n-1)//2,n)==n-1
    data=(lean/"First.lean").read_text()
    params=[int(v) for v in re.findall(r'^def [DEPC]0 : ℕ := (\d+)$',data,re.M)]
    tab=table(14050)
    assert tuple(params)==tab
    coeffs=re.findall(r'\(u := (\d+)\) \(v := (\d+)\)',data)
    assert len(coeffs)==2
    for n,(u,v) in zip([q,p],coeffs,strict=True):
        relation(n,14050,tab,int(u),int(v))
        assert tab[0]>n and n*14051-1>=5*2**16968
    print("terminal cap floors at Y0",5*2**16968//p,5*2**16968//q)
    assert 1000*(5*2**16968) <= 2718*5395*q
    return p,q,X

def audit():
    p0,q0,X=first()
    Y=5*2**16968
    assert X < Y
    data=here/"certificate.txt"
    records=data.read_text().splitlines()
    assert len(records)==23
    print("certificate",sha256(data.read_bytes()).hexdigest())
    zlist=[]
    tab=table(37)
    assert tab==(5342931457063200,12252240,436077930,22448787204820163)
    F=lcm(*range(14,33))
    assert F==lcm(*range(1,33))==144403552893600
    joint=sum(F//j for j in range(14,33))
    for i,line in enumerate(records):
        j,p,u,v,seen,trials=map(int,line.split())
        assert i==j and 1<=trials<=seen
        assert p%2 and p>2 and all(p%d for d in range(3,isqrt(p)+1,2))
        pt=pow(p,367)
        z=14*pt
        q=z+1
        # Use base 2 directly. Reject nontrivial common factors.
        h=pow(2,(q-1)//p,q)
        assert h>1 and gcd(q,h-1)==1 and pow(h,p,q)==1 and q<pt*pt
        relation(p,37,tab,u,v)
        assert 25*Y<=27*z and q<=Y and Y%2==0
        Y=Y*5//2
        assert Y*1000<=2718*z and Y//pt<=37 and Y//q==2
        assert Y//pt>=35 and tab[0]>p
        print(i,p,"floor",Y//pt,Y//q,"bits",q.bit_length(),"verified")
        zlist.append((z,pt,p))
    last=0
    for (z,t,p),(next_z,_,_) in zip(zlist,zlist[1:]):
        assert z+1<next_z and 32<=(next_z-1)//t<=37
        # Even the whole [14,32] subrow alone is too large to clear
        # by the direct size criterion. No lower cofactor is needed.
        assert 14*t*27>10*next_z and min(F,joint)>p
        last+=1
    z=zlist[0][0]
    assert X<z and ((z-1)//p0)>=13000 and ((z-1)//q0)>=13000
    D=lcm(*range(1,13001))
    assert D>q0>p0
    assert Y==5**24*2**16945 and 2**17000<Y<2**17001 and len(str(Y))==5118
    assert 1685762288*X<Y<1685762289*X
    print("successive joins beyond the size-only test",last,"plus the terminal join")
    print("covered X < M <= Y, 5109 to 5118 digits, floor(Y/X)",Y//X)
    print("decimal SHA-256 of Y",sha256(str(Y).encode()).hexdigest())

if __name__=="__main__":
    audit()
