"""Rational certificates on ordered simplices. Only node suggestions use floats."""
from fractions import Fraction as F
from math import cos,pi,lcm
J=10**6
S=10**20
def nodes(n):
    xs=[round(J*(1-cos(pi*i/n))/2) for i in range(n+1)]
    assert xs==sorted(set(xs)) and xs[0]==0 and xs[-1]==J
    def weight(y):
        p=[1];d=1
        for x in xs:
            if y==x:continue
            p=[-x*i+z for i,z in zip(p+[0],[0]+p)]
            d*=y-x
        return sum(F(t*J**k,d*(k+1)) for k,t in enumerate(p))
    w=[weight(x) for x in xs]
    assert min(w)>0 and all(sum(u*x**k for u,x in zip(w,xs))==F(J**k,k+1) for k in range(n+1))
    return [(x,int(S*u)) for x,u in zip(xs,w)]
rule=nodes(36)
def clip(poly,i,c,sign=1):
    out=[]
    for a,b in zip(poly,poly[1:]+poly[:1]):
        x,y=sign*(a[i]-c),sign*(b[i]-c)
        if x>=0:out.append(a)
        if x*y<0:out.append(tuple((x*z-y*t)/(x-y) for t,z in zip(a,b)))
    return out
def parts(s):
    b=F('.474')
    # ordered x<=y<=z and x+y+z=1
    base=[(F(0),F(0),F(1)),(F(1,3),)*3,(F(0),F(1,2),F(1,2))]
    base=clip(clip(base,0,s),2,1-b,-1)
    polys=[base]
    for i in range(3):
        cuts={b-s,F(1,2),F(1,3)}
        t=s
        while t<1:
            t*=2
            cuts.add(t)
        for c in sorted(cuts):
            polys=[w for p in polys for w in ([clip(p,i,c),clip(p,i,c,-1)] if min(a[i] for a in p)<c<max(a[i] for a in p) else [p])]
    for p in polys:
        for j in range(2,len(p)):
            yield (p[0],p[j-1],p[j])
    cuts={s,b-s,F(1,2),F(1,3)}
    while s<F(1,4):
        s*=2
        cuts.add(s)
    xs=sorted(cuts)
    for x,y in zip(xs,xs[1:]):yield ((x,1-x),(y,1-y))
def vertices(simplex):
    den=lcm(*(v.denominator for p in simplex for v in p))
    a,b,*rest=[[int(v*den) for v in p] for p in simplex]
    if not rest:
        for u,w in rule:yield [(J-u)*x+u*y for x,y in zip(a,b)],den*J,w
    else:
        c=rest[0]
        for u,w in rule:
            for v,z in rule:yield [(J-u)*J*x+u*((J-v)*y+v*t) for x,y,t in zip(a,b,c)],den*J**2,w*z*u
def run(t):
    B=474
    s=F(t,1000)
    K=B-2*t
    sums=[[F(0)]*6 for _ in range(2)]
    count=0
    for simplex in parts(s):
        r=len(simplex)
        assert all(sum(p)==1 for p in simplex)
        assert all(max(z)<=2*min(z) for z in zip(*simplex))
        a,b=simplex[:2]
        if r==2:
            scale=(b[0]-a[0])/S**2
        else:
            c=simplex[-1]
            scale=abs((b[0]-a[0])*(c[1]-a[1])-(c[0]-a[0])*(b[1]-a[1]))/(J*S**3)
        if scale==0:continue
        mid=[sum(x)/r for x in zip(*simplex)]
        marked=sum(F(1,3)<x<=F(1,2) for x in mid)
        low=[i for i,x in enumerate(mid) if x<=F(1,2)]
        # Evaluate the polynomial for THIS side of each boundary.
        z=[0]*6
        for x,d,w in vertices(simplex):
            count+=1
            den=x[0]*x[1]*(x[2] if r==3 else 1)
            g=min(K*d,1000*x[0]-t*d) if r==2 else min(1000*x[0]-t*d,(1000-2*B+t)*d,(1000-B)*d-1000*x[2])
            assert 0<=g<=K*d
            p=S*g*d**(r-1)
            q=K*den
            c0=d-2*sum(x[i] for i in low)
            for i,term in enumerate([p//q,p*g//(q*K*d),p*max(1-marked,0)//q,p*max(marked-1,0)//q,p*max(c0,0)//(q*d),p*max(-c0,0)//(q*d)]):
                z[i]+=w*term
        sums[r-2]=[a+scale*q for a,q in zip(sums[r-2],z)]
    # positive cubature, product of reciprocal sums to degree 10 on each axis.
    q=F(1,3**11)
    upper=(1+q)**3/(1-q)**3
    print('s =',t,'/1000, nodes:',count)
    for i,row in enumerate(sums):
        print('degree',i+2,[(int(10**7*x),int(10**7*(x+F(1,10**12))*upper)+1) for x in row])
    a,b=sums
    sg=[1+a[0]-b[0]-2,-1+a[2]-a[3]-b[2]+b[3],-1+a[4]-a[5]-b[4]+b[5]]
    print('total mean, square, plain, marked, weighted',*(round(float(x),8) for x in [1+a[0]+b[0],1+a[1]+b[1]]+sg))
    if t==12:
        assert 1+(a[0]+b[0]+F(2,10**12))*upper<F('2.4903')
        assert 1+(a[1]+b[1]+F(2,10**12))*upper<F('1.8746')
        for x,y in zip(sg,['.289','.162','.3353']):assert abs(x)+F('.0001')<F(y)
if __name__=='__main__':run(12)
