"""Finite local attack on signed reductions. These are controls on the derivation."""
from math import gcd,lcm,prod
from fractions import Fraction as F
from itertools import product, combinations
from collections import Counter

def inv(n,m):
    return pow(n,-1,m)

def crt(rows):
    x=0
    m=1
    for r,l in rows:
        g=gcd(m,l)
        if (r-x)%g:
            return None
        x+=m*(((r-x)//g*inv(m//g,l//g))%(l//g))
        m=lcm(m,l)
    assert 0<=x<m and all((x-r)%l==0 for r,l in rows)
    return x,m

def phi(m):
    return sum(gcd(m,j)==1 for j in range(m))

def smooth():
    stat=Counter()
    for q,r,s,F0 in product([1,2,3,5],[1,7,11,13,77],[1,17],[1,4,9]):
        if gcd(q,F0)!=1:
            continue
        for A,B,n,h in product([-1,1,3],[2,3],[1,3,11,23],range(-9,10)):
            if not h or gcd(n,F0*q*r*s)>1:
                continue
            a0,b=1,-1
            m,M=crt([(A*inv(B*n,r*s),r*s),(b*inv(n,q),q),(a0*inv(n,F0),F0)])
            j=(h*inv(r,F0*q))%(F0*q)
            rhs=(F(h*A*inv(B*F0*q*n,r*s),r*s)
                 +F(b*j*inv(F0*s*n,q),q)+F(a0*j*inv(q*s*n,F0),F0))
            assert (F(m*h,M)-rhs).denominator==1
            stat["total"]+=1
            stat["nonunit"]+=gcd(h,F0*q)>1
            stat["negative"]+=h<0
            stat["zero_class"]+=j==0
    print("smooth CRT",sorted(stat.items()))

def columns():
    stat=Counter()
    collisions=0
    for q,s,Delta,a,b,r in product([1,2,3],[1,2,5],[1,2,3,5],[1,2,7],[1,3,11],[1,2,3,7,13]):
        if any(gcd(u,v)>1 for u,v in combinations([q,s,Delta,a,b,r],2)):
            continue
        h0=q*s*Delta
        U1,U2=h0*a*b,h0*r
        L=lcm(U1,U2)
        # Check the common comparison density and the two mixed densities as rationals.
        p1,p2,pL,p0=map(phi,[U1,U2,L,h0])
        assert F(pL,L*p1*p2)==F(1,L*p0)==F(phi(r),r*U1*p2)==F(phi(a*b),a*b*U2*p1)
        for n1 in range(1,41):
            if gcd(n1,U1)>1:
                continue
            for n2 in range(1,41):
                if n1==n2 or gcd(n2,U2)>1 or gcd(n1,n2)>1:
                    continue
                A,B=-1,1
                rows=[(A*inv(n1,U1//q),U1//q),(A*inv(n2,U2//q),U2//q),
                      (B*inv(n1,q),q),(B*inv(n2,q),q)]
                value=crt(rows)
                assert (value is None)==((n1-n2)%h0!=0)
                if not value:
                    collisions+=1
                    continue
                x,l=value
                t=(n1-n2)//(s*q)
                assert l==L and t%Delta==0
                J=inv(Delta*a*b*n2,r*n1)
                c=F(A,L*n1)+F(A*t*J,r*n1)+F((B-A)*inv((L//q)*n1,q),q)
                assert (c-F(x,L)).denominator==1
                stat["total"]+=1
                stat["shared_q"]+=q>1
                stat["nontrivial_intersection"]+=Delta>1
                stat["opposite_one"]+=gcd(n1,r)>1
                stat["opposite_two"]+=gcd(n2,a)>1
                stat["negative_t"]+=t<0
    assert all(stat.values()) and collisions>0
    print("joint CRT",sorted(stat.items()),"incompatible",collisions)

def determinant():
    totals=Counter()
    for q,a,b,h,k in product(range(1,14),range(1,10),range(1,10),range(-6,7),range(-6,7)):
        if not h*k or gcd(a*b,q)>1:
            continue
        delta=h*b-k*a
        count=sum((h-j*a)%q==(k-j*b)%q==0 for j in range(q))
        assert count==int(delta%q==0)
        totals["zero" if not delta else "nonzero"]+=1
        totals["nonunit"]+=gcd(h*k,q)>1
        for c in [1,4,7,15]:
            if gcd(c,a*b)>1:
                continue
            assert (h*inv(a,c)-k*inv(b,c)-delta*inv(a*b,c))%c==0
        d=7
        if gcd(d,a*b*q)>1:
            continue
        assert (F(h*inv(d,a*q),a*q)-F(k*inv(d,b*q),b*q)
                -F(delta*inv(d,a*b*q),a*b*q)).denominator==1
    print("determinant",sorted(totals.items()))

if __name__=="__main__":
    assert __debug__
    smooth()
    columns()
    determinant()
    print("PASS")
