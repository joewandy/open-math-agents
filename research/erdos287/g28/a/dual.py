"""Verify the survey without using its inverse-mod-p code, classifier, or prime test.

Start with the demanded mass D/K, remove nonempty complementary terms
using a cyclic bitset, then inspect the targets for each low subset.
The extra sum excluding K is checked with an explicit nonempty flag.
"""
from collections import Counter
from hashlib import sha256
import json
from math import isqrt, lcm
from pathlib import Path

def primes():
    flag = bytearray([1])*65537
    for q in range(2,isqrt(65536)+1):
        if flag[q]:
            for z in range(q*q,65537,q):
                flag[z]=0
    return [q for q in range(2,65537) if flag[q]]

def check(k,b,p,d):
    # Work in the additive group of residues divided by no unit. Interpret
    # bit r as a mass of -r. Thus adding a weight shifts right.
    index=(1<<p)-1
    def plus(v,w):
        c=w%p
        return (v >> c) | ((v << (p-c)) & index)
    with_k=1<<((-d//k)%p)
    others=0
    assert with_k!=1
    last=0
    for i in range(k-1,b,-1):
        with_k|=plus(with_k,d//i)
        others|=plus(others|1,d//i)
        if not last and with_k%2:
            last=i
    choices=[]
    for mask in range(2**b):
        low=[j for j in range(1,b+1) if (mask>>(j-1))%2]
        if with_k >> (sum(d//j for j in low)%p) & 1:
            choices.append(mask)
            if low: last=max(last,min(low))
    if not choices:
        category='no_endpoint'
    elif 0 in choices:
        category='survives'
    else:
        single=any(all(c&(1<<j) for c in choices) for j in range(b))
        category=('single' if single else 'joint')+('_live' if others%2 else '_dead')
    return sum(2**i for i in choices),others%2,last,category

def verified():
    P=primes()
    record=[json.loads(line) for line in Path(__file__).with_name('survey.jsonl').read_text().splitlines()]
    assert [r['K'] for r in record]==list(range(16,25))
    for item in record:
        k=item['K']
        d=lcm(*range(1,k+1))
        b=max(j for j in range(k) if 100000*j<=13533*k)
        assert b==item['b']
        counters=Counter()
        ledger={}
        sig=sha256()
        for p in P:
            if p<=k: continue
            t,n,f,key=check(k,b,p,d)
            sig.update(f"{k},{p},{t},{n},{f}\n".encode())
            counters[key]+=1
            if key.startswith('joint'):
                ledger.setdefault((t,n),[]).append(p)
            yield k,p,b,t,n,f,key
        assert item['joint']==[dict(count=len(z),first_prime=min(z),trace=t,other=n)
                              for (t,n),z in sorted(ledger.items())]
        assert counters==item['counts'] and sum(counters.values())==item['total']
        assert sig.hexdigest()==item['sha256']

def main():
    assert __debug__
    rows=list(verified())
    totals=Counter(r[6] for r in rows)
    excluded=[r for r in rows if r[3] and r[3]%2==0]
    def show(name,rs):
        print(name,'pairs',len(rs),'bases',len({r[1] for r in rs}))
    print('Counts',dict(sorted(totals.items())))
    show('Population',rows)
    show('Endpoint loss',excluded)
    show('No common low', [r for r in excluded if r[6].startswith('joint')])
    show('No common low and high row active',[r for r in excluded if r[6]=='joint_live'])
    show('Every nonempty low choice and high row active',[r for r in excluded if r[4] and r[3]==(1<<(1<<r[2]))-2])
    show('Same, three low bits',[r for r in excluded if r[4] and r[3]==254])
    print('All classifications, first-index optima and nine digests match.')

if __name__=='__main__': main()
