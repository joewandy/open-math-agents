"""Directed rational scale, comparison and error checks. No endpoint integer is built."""
from fractions import Fraction as F
import sys, hashlib
from pathlib import Path
p=Path('/src/g22/adversarial/switch_check.py')
assert hashlib.sha256(p.read_bytes()).hexdigest()=="3b15795ca0e3a7c19beccf12cf8a3f61771c3d9de48d596965405fd66d262db6"
sys.path.insert(0,str(p.parent))
from switch_check import log_bounds,lo,hi,SCALE
def report(label,l,u):
    print(label,'in units 1e-15',int(lo(l)*SCALE),int(hi(u)*SCALE))
def check(m):
    J=m+4
    eta,delta,y=map(F,(".00943",".0095","1e-13"))
    # k = 11*2^m
    l,h=log_bounds(F(2))
    u,v=log_bounds(F(11,8))
    u+=(m+3)*l
    v+=(m+3)*h
    report("log k",u,v)
    assert 3900<u<v<4000
    tot=10000*J*121
    a=tot.bit_length()-1
    lc,hc=log_bounds(F(tot,2**a))
    # third natural logarithm of 2^(2^R) = log(R log 2 + log log 2)
    low,high=(a+2*m)*l+lc-log_bounds(1/l)[1]-F('1e-20'),(a+2*m)*h+hc-log_bounds(1/h)[0]
    report("ln ln ln cutoff",low,high)
    assert high<7900
    assert F("2.718")**18*y*u>eta
    assert F("2.719")**16*(y*v/eta+F(1,2**m))<1
    # Allow 0.001 for the harmonic-sum errors.
    small=eta*(u-F('18.001'))**2/((1+F('1e-10'))*v)
    big=eta*(v-F('15.999'))**2/((1-F('1e-10'))*u)
    report("T",small,big)
    assert eta*(1+1/u)/(1-F('1e-10')) < F(".009433")
    reserve=F(".000066")
    assert delta-F(".009433")-4*y > reserve
    assert F("1.01")*eta*y/u/reserve**2 < F("1e-10")
    assert 2*F(".48")+2*delta<F(".98") and F(".48")+2*delta<F(".4991")
    assert 2*delta+F(31,32)<F(".99")
    U=F('3.261918')
    assert (2/F('.560')+F('.00015'))*(1+F('1e-9')) < F('3.572')
    assert (2/F('.553')+F('.00015'))*(1+F('1e-9')) < F('3.62')
    vnew=U+F('3.62')*F('.0424')-F('.048')*F('.03877')+F('.00047')
    report("new rate upper",vnew,vnew)
    old=F('3.263488723836966526')+2/F('.553')*F('.04239734322212397543')
    report("old ideal price lower",old,old)
    assert vnew<F('3.4141') and old>F('3.4168')
    e=F('.00001')
    def margin(r,t,eps):
        return 1-8*eps-3*r/11-(F('2.52')+6*eps)/t
    ll=margin(F('3.4141'),small,e)
    hh=margin(F('3.4168'),big,0)
    report("new margin lower",ll,ll)
    report("old ideal margin upper",hh,hh)
    assert hh<0<ll
    assert F('36.7')<small and big<F('36.9')
    assert margin(F('3.4141'),F('36.7'),e)>0>margin(F('3.4168'),F('36.9'),0)
    # H and b' in the imported scale estimates, with k+3 < 2k.
    H=100*(10**18+20+J)
    assert 10**6*2*10**12*2*H<2**(m//10)
    assert 10**6*2*H*10**100<2**(m//5)
    assert 10**100<J*2**(m//5)
check(5665)
