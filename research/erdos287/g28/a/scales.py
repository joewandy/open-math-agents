"""Exact bounds and nonvacuity checks in both live windows.

No expansion of the prime survey. The unsurveyed part uses a height
bound, not a classification of further bases.
"""
from collections import Counter
from fractions import Fraction
from math import lcm
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from survey import scan,small_prime,classify
from joint import masks,bits,PrimeRow,Word

def first_over(k,p,N):
    lo,hi=0,1
    while k*p**hi<=N:
        lo,hi=hi,hi*2
    while hi-lo>1:
        e=(lo+hi)//2
        if k*p**e<=N: lo=e
        else: hi=e
    assert k*p**(hi-1)<=N<k*p**hi
    return hi

def main():
    assert __debug__
    D=lcm(*range(1,25))
    C=sum(D//j for j in range(1,25))
    assert D==5354228880 and C<2**35
    print('D, upper numerator, power bound',D,C,2**35)
    R=29*1066001**849-1
    d=1+2675*2**17000*lcm(*range(1,321))
    cuts=[(R,12196*d),(12220*d,2**34000)]
    assert 2**17000<=R<12196*d<12220*d<2**34000
    survivors=[]
    for p in range(17,65537):
        if not small_prime(p): continue
        for k in range(16,min(25,p)):
            t,n,f=scan(k,p)
            if t and t%2==0:
                assert 100000*f<=13533*k
                survivors.append((k,p,t,f,classify(k,t,n)))
    assert len(survivors)==7997 and min(Fraction(p,k) for k,p,*_ in survivors)==Fraction(1181,16)
    assert 16*65537>24*1181
    print('Tight ratio',[row for row in survivors if 16*row[1]==1181*row[0]])
    for k,p in [(16,1181),(24,20107)]:
        H=sorted([bits(j) for j in masks(PrimeRow(Word(2,k*p),p))])
        b=13533*k//100000
        print('k,p',k,p,'counts',len(H),sum(k in J for J in H))
        print('Unanchored high witness',next(J for J in H if J and min(J)>b))
        for u in range(1,1<<b):
            low=[j for j in range(1,b+1) if u>>(j-1)&1]
            print(low,next(J for J in H if k in J and [j for j in J if j<=b]==low))
    # Cardinalities count distinct integers by unique largest prime, valuation, quotient.
    for a,z in cuts:
        assert 65536*(a+1)<z
        total=Counter()
        for k,p,t,f,key in survivors:
            start=first_over(k,p,a)
            stop=first_over(k,p,z-1)
            assert start<stop and k*p**start<65536*(a+1)
            total['all']+=stop-start
            total[key]+=stop-start
            if key=='joint_live' and t==254: total['triples']+=stop-start
            if (k,p) in [(16,1181),(24,20107)]: print(k,p,'exponents',start,'to',stop-1)
        print('strict',a.bit_length(),z.bit_length(),dict(sorted(total.items())))
    # Simultaneous recurrence envelope, not a search for the index.
    B=4096
    assert 1180*(B+1)**2 < 1181*B**2
    assert 12220*d<2**18000
    assert (B*2**35)==2**47
    assert 1181*B*2**18000 < 2**18024
    assert 4+18024 < 2**15
    assert 15+47*2**35 < 2**41
    lean=(Path(__file__).resolve().parents[1]/'proof/G28Location.lean').read_text()
    assert ('1 + '+str(2675*lcm(*range(1,321)))+' * 2^17000') in lean
    print('Bracket inequalities and second-interval envelope checked')

if __name__=='__main__': main()
