"""Exact rational checks on the score, powers, and two tower comparisons."""
from fractions import Fraction as F
import sys, hashlib
from pathlib import Path

p = Path('/src/g22/adversarial/switch_check.py')
assert __debug__
assert hashlib.sha256(p.read_bytes()).hexdigest()=="3b15795ca0e3a7c19beccf12cf8a3f61771c3d9de48d596965405fd66d262db6"
sys.path.insert(0,str(p.parent))
from switch_check import log_bounds,lo,hi,SCALE

def report(label,l,h):
    print(label,'in units 1e-15',int(lo(l)*SCALE),int(hi(h)*SCALE))

m=4079
J=m+4
k=11<<m
R=10000*J*k*k
assert 2**8190<R<2**8192<2**8200
assert (2**434)+3 < R
print("bits in 10000 J k^2",R.bit_length(),"strictly between 2^8190 and 2^8192")
print("42 * 30^r with r=2^(2^a) lies strictly between 2^r and 2^(8r) for r>2")
print("a=8200 above. a=434 below.")
l,h=log_bounds(F(2))
u,v=log_bounds(F(11,8))
u+=(m+3)*l
v+=(m+3)*h
report("log k",u,v)
assert 2828<u<v<2831
b=R.bit_length()-1
rl,rh=log_bounds(F(R,2**b))
# log(log(log(2^(2^R)))) = log(R log 2 + log(log 2)).
report("third natural log at internal cutoff",b*l+rl-log_bounds(1/l)[1]-F('1e-20'),b*h+rh-log_bounds(1/h)[0])
report("third natural log at simple cutoff",8192*l-log_bounds(1/l)[1]-F('1e-20'),8192*h-log_bounds(1/h)[0])

eta,delta,y,lam=map(F,(".01249",".0125","1e-14",".474"))
assert F("2.718")**20*y*(u-19)>eta
assert F("2.719")**19*(y*(v-19)/eta+F(1,k))<1
err=F("1e-10")
small=eta*(1-err)*(u-F("20.001"))**2/((1+err)*(v-19))
big=eta*(v-F("18.999"))**2/((1-err)*(u-19))
report("T",small,big)
assert 35<small<big<36
assert eta*(1+F(".001")/(u-19))/(1-err) < F(".0124901")
reserve=F(".000009")
assert delta-F(".0124901")-4*y > reserve
cheb=F("1.01")*eta*y/((u-19)*reserve**2)
report("tail cost",0,cheb)
assert cheb<F("1e-9")
assert 2*lam+2*delta<F(".98") and lam+2*delta==F(".499")
assert 2*delta+1-F(4,68)<F(".98")
assert 2*delta+F(".5")<F(".9")
assert F(".499")+F(".5")<1
assert (2/F(".56986")+F(".00015"))*(1+F("1e-9")) < F("3.511")
assert F(".00015")*F("3.1")+F("1e-6") < F(".00050")
rate=F("3.273362")+F("3.511")*F(".035254")+F(".00050")
report("rounded upper rate",rate,rate)
assert rate<F("3.398")
e=F(".00001")
pay=1-8*e-3*F("3.398")/11-(3-lam+6*e)/35
report("margin lower",pay,pay)
assert pay>F(".001")
# Size guards inherited from G35's scale check.
H=100*(10**18+20+J)
assert 10**6*2*10**12*2*H<2**(m//10)
assert 10**6*2*H*10**100<2**(m//5)
assert 10**100<J*2**(m//5)
assert F("2.997")*F("2.718")>F("8.0001")
print("PASS")
