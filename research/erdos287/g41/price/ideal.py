"""Exploratory LP. Simultaneous roughness tests on the SAME profile law."""
from collections import Counter
from functools import cache
from math import log,prod,comb,factorial
from array import array
import sys
import numpy as np
from scipy.optimize import linprog
from scipy.integrate import cumulative_trapezoid
from scipy.sparse import coo_matrix, vstack, hstack,eye

def marks(n,q):
    yield ()
    for a in range(q,n):
        for x in marks(n-a-1,a):
            yield (a,)+x

def profiles(n,q,k=0):
    if 0<n<k:
        yield ()
    for a in range(q,n):
        if n-a>a or n-a<k+1:
            for x in profiles(n-a,a,k+1): yield (a,)+x

@cache
def slice_weight(r,m):
    return sum((-1)**i*comb(r,i)*(m-i)**(r-1) for i in range(m))/factorial(r-1)
def law(n,x,upper):
    r=len(x);m=n-sum(x)
    if not (0<m<r):return 0.
    if upper:
        p=[1.]
        for i in x:
            p.append(0.)
            for j in range(len(p)-1,0,-1):p[j]+=p[j-1]*i/(i+1)
        value=p[m]/(comb(r,m)*prod(x))
    else: value=1/prod(j+m/r for j in x)
    return n*slice_weight(r,m)*value/prod(factorial(i) for i in Counter(x).values())
def curves(n,q):
    t=np.linspace(0,20,200001)
    U=np.full(len(t),2.);L=U*0
    for _ in range(20):
        x=t[20000:]-1
        u=np.interp(x,t,U)/x
        l=np.interp(x,t,L)/x
        L[20000:]=cumulative_trapezoid(u,x,initial=0.)
        U[20000:]=2+cumulative_trapezoid(l,x,initial=0.)
    return t,U,L
def trial(n,q,qmax,b,h,cut=1e-7,upper=1,steps=5):
    t,U,L=curves(n,q)
    @cache
    def charge(y):
        if not y:return (np.array([0.]),np.array([1.]))
        # grouped midpoint bins, weights integrate exactly for constants
        mp=y[0]
        i,w=charge(y[1:])
        v=np.arange(steps)/steps+mp
        a=np.log1p(1/(steps*v))/y.count(mp)
        ww=np.convolve(a,w)
        grid=np.arange(len(ww))/steps+sum(y)+.5*len(y)/steps
        return grid,ww
    ss=[]; pos={}
    for x in profiles(n,q):
        v=law(n,x,upper)
        if v>=cut:pos[x]=len(ss)+1;ss.append(v)
    amt=np.r_[1.,ss]
    ii=array('i');jj=array('i');vv=array('d')
    bd=[]
    kept=[]
    for z in range(q,qmax+1):
        for y in marks(int(n*b-1e-7),z):
            if (y and y[-1]>=n*.28) or len(y)>5: continue
            # all upper endpoints of retained marks fit individually and jointly
            assert sum(y)+len(y)<n*b
            left=(n*b-sum(y))
            if y and left<=z and z>q and z<y[0]: continue
            off,w=charge(y)
            lev=n*b-off
            u=w@(n*np.interp(lev/z,t,U)/lev)
            l=w@(n*np.interp(lev/z,t,L)/lev)
            row=len(bd)
            if not y: ii.append(row);jj.append(0);vv.append(1.)
            count=0
            for x in profiles(n-sum(y),z,len(y)):
                r=pos.get(tuple(sorted(x+y)))
                if r is None:continue
                coef=prod(comb(x.count(i)+y.count(i),y.count(i)) for i in set(y))
                ii.append(row);jj.append(r);vv.append(float(coef))
                count+=1
            bd.append((u,-l));kept.append(y)
    A=coo_matrix((vv,(ii,jj)),shape=(len(bd),len(amt))).tocsr()
    c=np.zeros(len(amt));c[0]=-1
    prices=np.array(bd)
    print("screen",n,q,qmax,b,h,cut,upper,steps,len(bd),len(amt),len(ii),round(sum(amt),6),flush=True)
    scale=np.maximum(1.e-12,prices[:,0])
    limits=np.tile(scale*1.05,2)
    # Scale each row and pay for any discrepancy on the retained profiles, bounding each signed mark coefficient.
    mat=A.multiply(1/scale[:,None]).tocsr()
    r=linprog(np.r_[c,limits],A_ub=hstack([vstack([mat,-mat]),-eye(len(limits))]),b_ub=(prices.T/scale).ravel(),bounds=list(zip(np.zeros(len(amt)),np.r_[10,h*amt[1:]]))+[(0,None)]*len(limits),method="highs-ipm",options={"time_limit":360,"primal_feasibility_tolerance":1.e-9,"dual_feasibility_tolerance":1.e-10})
    if r.success:
        y=r.ineqlin.marginals.reshape(2,-1)/scale
        w=y[1]-y[0]
        print("combination",str({",".join(map(str,k)):round(a,6) for k,a in zip(kept,w) if abs(a)>1.e-6}),flush=True)
        print("price",round(-r.fun,8),"active",np.sum(abs(y)>1e-7),"max coeff",round(abs(y).max(),4),flush=True)
    else:print(r.message,flush=True)

if __name__=="__main__":
    for cmd in sys.argv[1:]:
        n,q,r,b,h,c,u,s=cmd.split(",")
        trial(int(n),int(q),int(r),float(b),float(h),float(c),int(u),int(s))
