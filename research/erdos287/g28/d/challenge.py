"""Two specified zeros, fixed endpoints, every incident edge on either side.

All checks are exact integer checks. The large witnesses for unit mass
use the separate mathematical completion argument, not enumeration.
"""
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, lcm
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1] / 'support'))
from math287 import Word,PrimeRow
from math287.rows import small_prime
from joint import masks,bits

p=1129
def test(e):
    assert e%6==0 and small_prime(p)
    u=p**(e//2)
    t=u*u
    N=(3*u+1)*(6*u+3)
    m=N//3
    assert 3*m==N and 6*t<m<7*t and 18*t<N<19*t
    assert N>=2**17000 and N<(p*t)
    assert u%9==1 and u%8==1
    assert m==(3*u+1)*(2*u+1) and (2*u+1)%9==3
    B=isqrt(N)
    assert (3*u+1)<=B and 16<=B
    for j,r in [(8,2),(18,3)]:
        assert j*t-2==2*(r*u-1)*(r*u+1)
        assert m<j*t-2<j*t<N and r*u+1<=B
        assert (j*t-2)&(2**(1 if j==8 else 4)) and (j*t-2)%(2**(1 if j==8 else 4))==0
    w=Word(m,N,cover=False)
    row=PrimeRow(w,p,e)
    # Complete enumeration with the true interval, including both ends.
    actual={tuple(sorted(n//t for n in A)) for A in row.masks()}
    independent=set()
    for k in range(13):
        for J in combinations(range(7,19),k):
            r=sum((Fraction(1,j) for j in J),Fraction())
            if r.numerator%p==0:
                independent.add(J)
    assert actual==independent
    counts=[sum(set(d)<=set(J) for J in actual) for d in ((),(8,),(18,),(8,18))]
    assert counts==[4,1,1,0]
    # Both special zeros persist in the concrete grid seeds. The outside
    # neighbours, which divide the grid, serve their edges independently.
    for target in (8,18):
        J=next(J for J in actual if target in J)
        seed=w.selection({m,N,8*t-2,18*t-2}|{j*t for j in J})
        assert all(j*t-1 not in seed.members for j in (8,18))
        assert all((j*t-2 in seed.members and j*t in seed.members)==(j==target) for j in (8,18))
    return N,sorted(actual),counts

def prime_test(triple):
    p,e,a = triple
    assert p > 2 and all(p % j for j in range(2, isqrt(p)+1)) and e > 0
    t = p**e
    q = a*t + 1
    assert q > 4 and t >= isqrt(q)
    # At every prime divisor of q, the order of 2^a is t.
    # This would put even the least such divisor above sqrt(q).
    h = pow(2, a*p**(e-1), q)
    assert h > 1 and gcd(h-1,q) == 1 and pow(h,p,q) == 1

def g27_obstruction():
    prime_test((6632231, 750, 16))
    p=6632231
    t=p**750
    Q=16*t+1
    block=2**5600*3**3500*5**2350
    a=61*t//(2*block)
    M=a*block
    m=M//4
    assert 2**17000<=M and M==4*m and 30*t<M<31*t
    assert m<16*t<Q<M<2*Q
    # Even attaching all of a to one base leaves every power below sqrt M.
    assert (a*max(2**5600,3**3500,5**2350))**2<M
    row=PrimeRow(Word(2,M),p,750)
    H=[set(bits(z)) for z in masks(row)]
    assert any(16 in J for J in H)
    assert all(min(J)<m//t for J in H if 16 in J)
    print('G27 same-interval obstruction',M.bit_length(),a.bit_length(),len(H),
          sum(16 in J for J in H),sum(16 in J and min(J)*t>=m for J in H))

def main():
    assert __debug__
    g27_obstruction()
    R=29*1066001**849-1
    d=1+2675*(1<<17000)*lcm(*range(1,321))
    ranges=[(R,12196*d),(12220*d,1<<34000)]
    for left,right in ranges:
        e=6
        while 19*p**e<=left: e+=6
        if (3*p**(e//2)+1)*(6*p**(e//2)+3)<=left: e+=6
        M,masks0,counts=test(e)
        assert left<M<right
        print('p',p,'e',e,'bits',M.bit_length(),'masks',masks0,'counts',counts)
if __name__=='__main__': main()
