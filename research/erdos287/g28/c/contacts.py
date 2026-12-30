"""Check composite neighbours using complete masks and actual sites."""
from functools import lru_cache
from math import lcm
from pathlib import Path
import json,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1] / 'support'))
from math287.rows import small_prime
from joint import Word, PrimeRow, masks, bits

@lru_cache(None)
def get(M,p):
    row=PrimeRow(Word(2,M),p)
    assert p*p>M
    return tuple(frozenset(bits(mask)) for mask in masks(row))

def search():
    # First example by K,p,a, then by cofactor. Both signs are questions
    # about a single composite site. Keep the whole untrimmed alternative.
    answer={}
    for k in range(16,25):
        b=13533*k//100000
        for p in range(k+1,65537):
            if not small_prime(p): continue
            M=k*p
            legal=get(M,p)
            high=[J for J in legal if J and min(J)>b]
            if not any(k in J for J in high): continue
            for a in range(1,k):
                if any(a in J for J in high): continue
                low={tuple(sorted(j for j in J if j<=b)) for J in legal if a in J}
                if not low or set.intersection(*map(set,low)): continue
                z=a*p
                if 27*(z-1)<10*M: continue
                for s in (-1,1):
                    if s in answer: continue
                    for c in range(2,9):
                        q,r=divmod(z+s,c)
                        if r or q*q<=M or not small_prime(q): continue
                        if any(c in J for J in get(M,q)): continue
                        assert z+s==c*q and q!=p
                        answer[s]=dict(M=M,p=p,a=a,b=b,K=k,sign=s,q=q,c=c,
                                      contacts=[min(z,z+s),max(z,z+s)],
                                      low=sorted(low),high=sorted(next(J for J in high if k in J)),
                                      other_masks=len(get(M,q)))
                        break
                if len(answer)==2: return answer
        get.cache_clear()
    raise AssertionError('no control in the specified domain')

def quotient():
    k,p=11,5693
    M=k*p
    D=lcm(*range(1,k+1))
    C=sum(D//j for j in range(1,k+1))
    H=C//p
    g=13
    assert (C-p*g)%77==0 and max(g*g//4,H*(H-g))==42
    occupied=[J for J in get(M,p) if J]
    assert len(occupied)==1 and occupied[0]==set(range(1,k+1))-{4,10}
    assert 1 in occupied[0] and k in occupied[0]
    print('K=11 product screen', D,C,H,g,sorted(occupied[0]))

def alternative():
    # Every nonnegative contact weighting passes this G8 test. Each edge
    # can be served with probability 1/2 by each of its incident rows.
    starts=[258,328,369,370,406,423,434,558]
    options={29:({406},{434}),31:({434},{558}),37:({258,406},{369,370}),
             41:({328},{369}),43:({258},{558}),47:({328},{423}),53:({370},{423})}
    assert all(sum(a in j for pair in options.values() for j in pair)==2 for a in starts)
    assert all(len(set.union(*(options[p][i>>j&1] for j,p in enumerate(options))))<8
               for i in range(1<<7))
    print('G8 residual conflicts for 128/128 choices despite complete fractional coverage')

if __name__=='__main__':
    assert __debug__
    quotient()
    alternative()
    for s,d in sorted(search().items()):
        print(json.dumps(d,sort_keys=True))
