"""Entire finite survey. The unit of observation is one (K,p)."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'support'))
from math287.rows import small_prime

def scan(k,p):
    assert 16 <= k <= 24 and k < p
    b = 13533*k//100000
    # Every subset of the first b indices is a separate prescription.
    inv = [0] + [pow(j,-1,p) for j in range(1,k+1)]
    neg = (-inv[k])%p
    high = 1
    ring = (1<<p)-1
    nonempty = False
    first = 0
    for j in range(k-1,b,-1):
        w = inv[j]
        if high >> (p-w) & 1:
            nonempty = True
        high |= ((high<<w)&ring) | (high>>(p-w))
        if not first and high >> neg & 1:
            first = j
    # The low support u is attainable with K iff the high sites make up
    # exactly the outstanding residue. The empty high choice is allowed.
    sums = [0]
    for j in range(1,b+1):
        sums += [v+inv[j] for v in sums]
    trace = sum(((high >> ((neg-v)%p))&1)<<u for u,v in enumerate(sums))
    assert bool(trace&1)==bool(first)
    if not first:
        first = max(((u&-u).bit_length() for u in range(1,1<<b) if trace>>u&1),default=0)
    assert 0<=first<k and bool(first)==bool(trace)
    return trace, int(nonempty), first

def classify(k,t,n):
    b = 13533*k//100000
    if not t:
        return 'no_endpoint'
    if t&1:
        return 'survives'
    lowsets = [u for u in range(1,1<<b) if t>>u&1]
    assert lowsets
    common = (1<<b)-1
    for u in lowsets:
        common &= u
    typ = 'single' if common else 'joint'
    return typ + ('_live' if n else '_dead')

def main():
    assert __debug__
    primes = [p for p in range(17,65537) if small_prime(p)]
    for k in range(16,25):
        b = 13533*k//100000
        by_type = Counter()
        first,frequency = {},Counter()
        raw = []
        for p in primes:
            if p<=k:
                continue
            t,n,f=scan(k,p)
            raw.append(f"{k},{p},{t},{n},{f}\n")
            typ=classify(k,t,n)
            by_type[typ]+=1
            if typ.startswith('joint'):
                frequency[t,n]+=1
                first.setdefault((t,n),p)
        note=dict(K=k,b=b,total=len(raw),counts=by_type,
            joint=[dict(trace=t,other=n,first_prime=first[t,n],count=frequency[t,n])
                   for t,n in sorted(first)],sha256=hashlib.sha256(''.join(raw).encode()).hexdigest())
        if sys.argv[1:]==['rows']:
            sys.stdout.writelines(raw)
        elif len(sys.argv)==1:
            print(json.dumps(note,sort_keys=True,separators=(',',':')),flush=True)
        else:
            raise SystemExit('specify rows or no argument')
if __name__=='__main__':
    main()
