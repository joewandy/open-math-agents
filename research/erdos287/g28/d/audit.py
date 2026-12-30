"""Rational margin checks for the G28 proofs. No large-N enumeration.
Use the earlier audit's independently bounded exponential series.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial


@lru_cache(None)
def exp_interval(x):
    # For the positive arguments below the tail decreases at least geometrically.
    assert 0 <= x <= 60
    s = sum(F(x)**k / factorial(k) for k in range(181))
    return (s, s + 2*F(x)**181/factorial(181))


def lower(x):
    x=F(x)
    assert x>=0
    d=1+x.numerator//(60*x.denominator)
    return int(exp_interval(x/d)[0])**d if d>1 else exp_interval(x)[0]
def upper(x):
    return exp_interval(F(x))[1]

def checks():
    # For L >= 4800, a < log L <= b at the initial point.
    # The margins only improve by the monotonicities in Verification.md.
    L=4800
    a,b=F('8.47'),F('8.48')
    assert upper(a)<L<lower(b)
    assert upper('.69')<2<lower('.70') and upper('1.02')*F('.36')<1
    assert lower('1.04')*F('.36')>1 and upper('1.92')*F('.13')<1
    assert upper('2.01')*F('.13')<1
    assert lower(1)>F(100,37)+F('.001')
    assert F(13533,100000)<1/upper(2)<1/lower(2)<F(13534,100000)
    assert F(3,23)<F(13533,100000)<F(1,7)
    for k in range(16,25):
        b0=13533*k//100000
        assert F(b0,k)<=F(3,23) and 100000*b0<(13533-489)*k
    per=10**5
    assert (13533-1033)*8==per
    print("Gap and endpoint constants pass. Reciprocal exp(2) is between 0.13533 and 0.13534.")
    # Return. Each correction on an unpinned level has these reserves.
    R=L*b**2+3
    H=5*10**11*L*a**6
    assert R<F('.001')*H
    assert 5*10**11*b**6<L**5
    assert L-6*b-5>F('.988')*L
    assert F('.62')/2-F('.001')>F('.2')+F('.001')
    assert min(F('.62')-F('.001'),1)-F('.001')>F('.5')+F('.001')
    assert F('.2')/2>F('.001')*3
    assert 375000*L*a*a*10>32*R
    assert F('2.51012')*128*10**7/(5*10**11*F('.988'))<F('.01')
    assert 10*32*128*10**7<5*10**11
    assert lower(F('.01')*L)>6
    assert lower(F('.05')*L)>2*R*L**2
    assert lower(F('.04')*L)>10*L**6
    assert lower(F('.095')*L)>10**9*L**3
    assert lower(F('.25')*L)>10**9*L**6
    assert lower(F('.38')*L)>120
    assert (1+F(1,10**9)+(1+2/F('1.02')+F('.001'))/(2*F('.988')*L))/F('.988') < F('1.05')
    assert F('1.05')*(1+6*b)/L < F('.012')
    pool=F('.02')/(L*a*a)
    assert F('.96')+F('.501')*F('.012')*F('1.92')+F('3.01')*pool+F('1e-8')<1
    assert F('1.02')*(1-F('.012'))-pool-F('1e-8')>1
    assert F('.501')+pool+F('1e-8')<1
    assert F('560')+F(2,L)+1<600
    print("Return and terminal completion margins pass at log N = 4800.")
    # Repair: cardinality, Fourier savings, free strip and perturbation costs.
    assert 3*2*10**9*96<10**12 and 10**9//12>1
    assert F(10**9,12*64*64**2)>10
    assert lower(F('.1')*L)>800*10**12*L**3
    assert lower(F('.1')*L)>L+6
    assert F(5,2*L**2)+F(1,2*L)+F(3,4*L**2)<F(1,L)
    assert lower('.694')>2 and F('.694')+F(1,L)<F('.695')
    assert upper('4.60')<100 and F('.305')*F('4.60')-F('125.506')/L-F('.001')>F('1.30')
    assert F('.695')*F('1.03')+F('125.506')/L+F('.001')<F('.8')
    assert lower('1.03')*F('.36')>1
    assert F('.65')**2>F('.37')
    assert (F('.34')-F('1.64')/(L-2))*2>F('.6')
    assert F('.3')*40==12 and 12-3-2>2
    assert L**2>6*(100+2)
    assert lower(F('.5')*L)>10**12*L**3*10**9
    assert F(6*128*10**7,5*10**11)/(L*a*a)+F('1e-9')<F('1e-6')
    print("Grid reserve, free divisors, crossing and repair error budgets pass.")
    # Reach: L now means log X. The cofactor cap is bounded using L+1.
    L=11730
    assert F('.69')*17000==L
    assert lower('9.4')>L+1 and lower('2.25')>F('9.4')
    assert lower('27')>5*10**11 and lower('.4')>F('1.47')
    assert 5*10**11*F('9.4')**6<(L+1)**5
    assert L-6*F('9.4')>F('.988')*L
    assert (1+F('1.5')/(F('.988')*L))/F('.988')<F('1.013')
    # exp(L/2) dominates 1000 L (L+1)^6 (1 + sqrt(2)(L+1)/log(2)).
    assert 2**(L//2)>1000*L*(L+1)**6*(1+3*(L+1))
    total=1+27+F('9.4')+6*F('2.25')
    live=1+27+F('.4')+F('.001')+6*F('2.25')
    assert F("1.02")*total/L<F(".005")
    assert F("1.02")*live/L<F(".004")
    assert F("1.96")/(1-F(".37"))<4
    print("Doubling interval upper fractions pass below 0.005 and 0.004 respectively.")
if __name__=='__main__':
    assert __debug__
    checks()
