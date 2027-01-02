"""Directed least-two-prime partition for the four-prime calculation.
One unit of log size is 10^-8. All rounded costs are upper bounds.
"""
from functools import cmp_to_key
from sys import argv

ONE = 10**8
Q = 10**16
S = 1_200_000
W = 45_000_000
L = 47_400_000
A = 47_300_000
H = 5_200_100
assert L+S+H == ONE + 100 - 46_200_000
# Upward prices allowing for Mertens, conditional tilt and row transfer.
RATIO = 2_000_010
ALLOWANCE = 1  # in units of 1 / Q

def ceildiv(a,b):
    assert b > 0 and a >= 0
    return (a+b-1)//b

def log_upper(a,b):
    # log(b/a) <= t - t^2/2 + t^3/3, t=(b-a)/a
    u=b-a
    return ceildiv(Q*u*(6*a*a-3*a*u+2*u*u),6*a**3)

def bins(step,sign):
    edges={S,S+H}
    N=(L+S+H)//2 if sign>0 else (L+S)//2
    edges.update(range(S,N,step))
    edges.add(N)
    if sign<0:
        x=1
        while x<S:
            edges.add(x)
            x+=max(1,min(step,x//25))
    E=sorted(edges)
    assert all((b-a)*ONE > b for a,b in zip(E,E[1:]))  # lower log ratio
    assert E[0] == (S if sign>0 else 1) and 2*E[-1] == (L+S+H if sign>0 else L+S)
    return [(a,b,log_upper(a,b)) for a,b in zip(E,E[1:])]

def area2(p,q,f,G,sign):
    # Twice integral of triangular or trapezoidal profile.
    if p>=q: return 0
    if sign<0: return max(f-p,0)**2-max(f-q,0)**2
    assert G>=2*f
    def prim(x):
        return x*x-max(0,x-f)**2-max(0,x-G+f)**2+max(0,x-G)**2
    return prim(q)-prim(p)

def grid(sign,step,ns):
    assert sign in (1,-1) and step>0 and ns>0
    out=[]
    base,width=(L+S,H) if sign>0 else (L,S)
    cuts=[width*i//ns for i in range(ns+1)]
    sub=list(zip(cuts,cuts[1:]))
    E=bins(step,sign)
    for i,(a,b,la) in enumerate(E):
        for j in range(i,len(E)):
            c,d,lb=E[j]
            t=max(0,a+2*c-base)
            if t>=width: break
            g=b+d
            if sign>0:
                f=min(b-S,H)
                G=g-2*S
            else:
                f=min(b,S,g-S)
                G=0
            if f<=0: continue
            lam=A-g
            assert lam>=11_000_000
            # factor la*lb/Q^2, with half the mass in the triangular cell
            if (f<=t and sign<0) or (G<=t and sign>0): continue
            denominator=2 if i==j else 1
            numerator=la*lb
            coef=0
            for p,q in sub:
                lo=max(p,t)
                area=area2(lo,q,f,G,sign)
                if not area: continue
                def product(y):
                    return (ONE-base-y)*(base+y-g)
                D=min(product(lo),product(q))
                # area in log^2 units. Sum bounds before multiplying by logs.
                coef+=ceildiv(Q*area*ONE,2*W*D)
            if not coef: continue
            m=ceildiv(coef*numerator,Q*Q*denominator)+ALLOWANCE
            u=ceildiv(RATIO*ONE*f*numerator,10**6*lam*W*denominator*Q)+ALLOWANCE
            out.append((m,u))
    return out

def compare(r,s):
    return r[1]*s[0]-s[1]*r[0]

def pair(left,right):
    tagged=[(m,u,0) for m,u in left]+[(m,u,1) for m,u in right]
    tagged.sort(key=cmp_to_key(compare))
    prefix=[0,0]
    value=0
    for m,u,k in tagged:
        value+=m*prefix[1-k]
        prefix[k]+=u
    return ceildiv(value,Q)

def show(label,*vals):
    print(label,*(f"{u//Q}.{u%Q:016d}" for u in vals),flush=True)

def main(step,ns):
    pos,neg=[grid(sign,step,ns) for sign in (1,-1)]
    print("mesh",step,ns,"nonempty cells",len(pos),len(neg),flush=True)
    for k,rows in enumerate((pos,neg)):
        show("minus" if k else "plus",sum(m for m,u in rows),sum(u for m,u in rows))
    pp,pm,mm=[pair(x,y) for x,y in ((pos,pos),(pos,neg),(neg,neg))]
    show("pp pm mm",pp,pm,mm)
    cost=ceildiv(360*(pp+2*pm+mm),77)
    show("cost",cost)
    # Verify the optimized orientation against direct products, including ties.
    a,b=pos[::117],neg[::113]
    direct=sum(min(m*v,n*u) for m,u in a for n,v in b)
    assert pair(a,b)==ceildiv(direct,Q)
    if step==50000 and ns==12:
        assert pp<54774*(Q//10**6)
        assert pm<8093*(Q//10**6)
        assert mm<4672*(Q//10**6)
        assert cost<354*(Q//1000)
        assert 360*(54774+2*8093+4672) < 77*354000
        print("all strict comparisons passed")

if __name__=="__main__":
    main(*map(int,argv[1:]))
