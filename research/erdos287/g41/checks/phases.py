"""Direct finite checks of both divided phases. No analytic estimate is tested."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd,lcm,prod

def inv(a,m):
    return pow(a,-1,m)

def by_class(rows):
    """Incrementally enforce each of the original congruences on the integer m."""
    x,L=0,1
    for n,y,v in rows:
        assert gcd(n*y,v)==1
        r=y*inv(n,v)
        g=gcd(L,v)
        if (r-x)%g:return None
        x+=L*((r-x)//g*inv(L//g,v//g)%(v//g))
        L=lcm(v,L)
    assert 0<=x<L and all((n*x-y)%p==0 for n,y,p in rows)
    return x,L

def split(s,q,delta,d1,d2,b1,b2,n1,n2,alpha,opts,a1,a2,h):
    target,one,two,overlap,overlap2=opts
    cl=[(n1,alpha,s*a1*b1),(n2,alpha,s*a2*b2),
        (n1,target,q),(n2,target,q),(n1,one,d1),(n2,two,d2),
        (n1,overlap,delta),(n2,overlap2,delta)]
    m,L=by_class(cl)
    if delta>2:
        assert by_class(cl[:-1]+[(n2,-overlap2,delta)]) is None
    a=a1*a2
    D=d1*d2
    assert L==s*q*delta*a*b1*b2*D
    t=(n1-n2)//(s*q)
    z,c=n2*b1,n1*b2
    j=h*inv(a,q*delta*D)%(q*delta*D)
    assert (h-j*a)%(q*delta*D)==0
    k=(h-j*a)//D
    main=F(alpha*h,L*n1)
    corr=F(0)
    for n,v,y in [(n1,q,target),(n1,d1,one),(n2,d2,two),(n1,delta,overlap)]:
        corr+=F((y-alpha)*j*inv(L//a//v*n,v),v)
    mid=F(alpha*t*h*inv(delta*a1*d1*z,a2*d2*c),a2*d2*c)
    assert (F(h*m,L)-main-corr-mid).denominator==1
    exterior=F(alpha*t*j*inv(delta*d1*z,d2*c),d2*c)
    inside=F(alpha*t*k*inv(delta*a1*z,a2*c),a2*c)
    assert (mid-exterior-inside).denominator==1
    return F(h*m,L)-main,exterior+corr,j

def before_trace():
    # Fields s0, q, Delta, d1, d2, b1, b2, inner seeds for a1 and a2.
    samples=[
        (1,1,1,1,1,1,1,2,3),
        (2,3,5,7,11,13,17,19,23),
        (1,5,7,3,2,11,13,17,19),
        (1,2,15,7,1,11,13,17,19),
        (3,1,7,1,5,2,13,17,19)]
    stats=Counter()
    for s,q,delta,d1,d2,b1,b2,i1,i2 in samples:
        D=d1*d2
        R=q*delta*D
        for n1,t in product(range(1,30),[-3,-1,1,2,3]):
            n2=n1-t*s*q
            if n2<=0 or gcd(n1,n2)>1 or gcd(n1,s*q*delta*d1*b1)>1 or gcd(n2,s*q*delta*d2*b2)>1:continue
            for a1,a2,v1,v2 in [(1,1,i1,i2),(i1,1,1,i2),(i1,i2,i1,1),
                (i1,i2,1,i2),(i1*31,i2*37,i1*29,i2*41),(i1,i2,i1,i2)]:
                if gcd(a1*v1,n1)>1 or gcd(a2*v2,n2)>1:continue
                a=a1*a2
                other=v1*v2
                G=gcd(a,other)
                u=delta*lcm(a1,v1)
                v=lcm(a2,v2)
                z=n2*b1
                c=n1*b2
                assert gcd(u*z,v*c)==1
                for alpha,j in product([-1,1],sorted({0,1%R,2%R,R-1})):
                    overlap=-alpha
                    opts=(-alpha,alpha,-alpha,overlap,overlap*n2*inv(n1,delta)%delta)
                    args=(s,q,delta,d1,d2,b1,b2,n1,n2,alpha,opts)
                    h=j*a+R
                    left,outer,j1=split(*args,a1,a2,h)
                    for H in [j*other-R,j*other+2*R,j*other+R*other//G]:
                        if H==0:continue
                        right,out2,j2=split(*args,v1,v2,H)
                        assert j1==j==j2 and outer==out2
                        cross=h*other-H*a
                        assert cross%(R*G)==0
                        n=alpha*t*cross//(G*D)
                        final=F(n*inv(u*z,v*c),v*c)
                        assert (left-right-final).denominator==1
                        stats['combined']+=1
                        stats['zero']+=n==0
                        stats['shared inside on both sides']+=gcd(a1,v1)>1 and gcd(a2,v2)>1
                        stats['two Delta targets']+=(opts[-1]-opts[-2])%delta!=0
                        stats['nonunit frequency']+=gcd(h,R)>1
                        stats['crossed unit failure']+=gcd(n1,d2)>1 or gcd(n2,d1)>1
                        stats['wrong sign detected']+=(left-right+final).denominator!=1
                        stats['missing D detected']+=(left-right-D*final).denominator!=1
                        stats['missing G detected']+=(left-right-G*final).denominator!=1
    assert min(stats.values())>0
    for label,n in sorted(stats.items()):print(label,n)

def trace():
    stats=Counter()
    for a,big,delta,m,q,D,q2,D2,t,r in [
        (2,3,1,1,1,1,1,1,1,-1),
        (6,10,7,1,1,1,13,1,2,1),
        (6,10,1,7,7,11,7,1,-3,2),
        (3,3,2,2,1,5,1,1,2,3),
        (6,15,1,3,7,1,1,11,1,-2),
        (14,2,1,1,3,5,3,5,1,1),
        (2,2,1,6,1,3,1,1,1,-1)]:
        g=gcd(a,big)
        b=delta*m
        C=lcm(a,big)*b
        assert C==a*big*b//g and gcd(a*big,delta*q*D*q2*D2)==1
        alpha=-1
        q*=delta
        q2*=delta
        def residues(z,q,D,t,i):
            rr=[]
            for x,y in ((a,big),(big,a)):
                mod=q*D*x*b
                w=(q*alpha*t*z+i*a*big*b)%mod
                if w*2>mod:w-=mod
                # z/(G*C*D) and the additive rotation before Poisson.
                freq=y*(F(alpha*t*z,g*C*D)+F(i,q*D))
                assert (freq-F(w,mod)).denominator==1
                rr.append(w)
            assert (rr[0]-rr[1])%(q*D*b)==0
            return tuple(rr)
        def all_sides(q,D,t):
            side={}
            mult=Counter()
            for z in range(1,C):
                if gcd(z,C)>1:continue
                rows=[residues(z,q,D,t,i) for i in range(q*D)]
                assert len(set(rows))==len(rows)
                side[z]=rows
                mult.update(rows)
            assert max(mult.values())<=gcd(q*alpha*t,C)<=abs(alpha*t)*gcd(q,b)
            stats['unit lift maximum']=max(stats['unit lift maximum'],max(mult.values()))
            return side
        L=all_sides(q,D,t)
        R=all_sides(q2,D2,r)
        E=q*q2*alpha**2*t*r
        for z,values in L.items():
            for (u,v),(w,y) in product(values,R[inv(z,C)]):
                assert (u*w-E)%(a*b)==(v*y-E)%(big*b)==0
                stats['paired trace representatives']+=1
                stats['failure with independent unit']+=((u*R[z][0][0]-E)%(a*b)!=0)
                stats['reduced level']+=g>1
                stats['shared auxiliary and trace factor']+=gcd(q,b)>1
                stats['one product exact']+=((u*w==E)!=(v*y==E))
                stats['both products exact']+=u*w==v*y==E
    assert min(stats.values())>0
    for label,n in sorted(stats.items()):print(label,n)

if __name__=="__main__":
    assert __debug__
    before_trace()
    trace()
