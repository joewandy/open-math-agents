"""Test the last missed pair criterion and independent mass ceiling at small scales."""
from itertools import product
from math import gcd, isqrt, lcm
import sys
sys.path.insert(0,"/src/g40/finitetest")
from check import rows, bits


def upper_values(N, l, P, M, rowdata):
    # Maximize the numerator at each local residue, working backwards.
    ids = {}
    for i, (support, _) in enumerate(rowdata):
        for n in range(l, N+1):
            if support >> n & 1:
                ids[n] = i
    moduli = [lcm(*(n//gcd(n, P) for n in range(l,N+1) if h >> n & 1))
              for h, _ in rowdata]
    assert all(1 < d <= N for d in moduli)
    mass = 0
    bins = [{0:0} for _ in rowdata]
    out = {}
    for n in range(N, l-1, -1):
        value = M//n
        if n not in ids:
            mass += value
        else:
            i = ids[n]
            d = moduli[i]
            assert (d*P) % n == 0
            add = (d*P//n)%d
            old = bins[i]
            new = old.copy()
            for r, v in old.items():
                s = (r+add)%d
                new[s] = max(v+value,new.get(s,0))
            mass += new[0]-old[0]
            bins[i] = new
        out[n] = mass
    return out


def project(l,N,H,table):
    end = (1<<l)|(1<<N)
    assert not (end & H)
    early = relaxed = wrong_step = N+1
    trials = 0
    for choices in product(*(b for _,b in table)):
        Y = sum(choices)
        assert not (Y & ~H)
        f = min((Y & -Y).bit_length()-1 if Y else N,N)
        dead = H ^ Y
        pairs = dead & (dead>>1)
        j = pairs.bit_length()-1
        t = j+2 if pairs else l
        relaxed = min(relaxed,t)
        if t <= f:
            early = min(early,t)
            if H >> t & 1:
                assert Y >> t & 1
        bad = j+1 if pairs else l
        if bad <= f:
            wrong_step = min(wrong_step,bad)
        trials += 1
    return early,relaxed,wrong_step,trials


def by_start(l,N,H,table,M):
    # A separate test with the start fixed first. Fill every free site.
    vals = {n: M//n for n in range(l,N+1)}
    maxima = {}
    first = None
    for m in range(l,N+1):
        free = bits(n for n in range(m,N+1) if not H >> n & 1)
        mass = sum(v for n,v in vals.items() if free >> n & 1)
        legal = []
        for _,family in table:
            masks = [y for y in family if y % (1<<m) == 0]
            legal.append(masks)
            mass += max(sum(v for n,v in vals.items() if y >> n & 1) for y in masks)
        maxima[m] = mass
        if first is None:
            for choice in product(*legal):
                sel = free | sum(choice)
                if not (sel >> m & 1):
                    continue
                seq = [n for n in range(m,N+1) if sel >> n & 1]
                if all(y-x <= 2 for x,y in zip(seq,seq[1:])):
                    first = m
                    break
    return first, maxima


def all_words(l,N,P,M):
    # No row variables. Enumerate every original list ending at N once.
    q = [0] * (N+1)
    early = N
    unit = N+1
    targets = {}
    sums = [M//N]
    for m in range(N,l-1,-1):
        if m < N:
            sums += [s + M//m for s in sums]
        for code,s in enumerate(sums):
            if s*P % M:
                continue
            q[m] = max(q[m],s)
            if m != N and code < 1<<(N-m-1):
                continue
            hole = ((1<<(N-m))-1) ^ code
            if hole & (hole>>1) == 0:
                early = min(early,m)
                targets[s] = m
                if s == M:
                    unit = min(unit,m)
    assert targets and min(targets.values()) == early
    # Positive controls at every total that really has a grid cover.
    for s,m in targets.items():
        u = max(v for v in range(l,N+1) if q[v]>=s)
        assert early <= m <= u
    return early,{m:q[m] for m in range(l,N+1)},unit,len(targets),sum(m<N for m in targets.values())


def main():
    count = checks = trials = covers = witness = mistaken = empty = 0
    masses = nont = 0
    ex1 = ex2 = None
    for N in range(6,91):
        M = lcm(*range(1,N+1))
        for h in sorted({isqrt(N), isqrt(N)+1, isqrt(N)+3, 2*isqrt(N), N//2}):
            if (h+1)**2 <= N:
                continue
            P = lcm(*range(1,h+1))
            if P % N:
                continue
            for l in sorted({max(2,(14*N+99)//100), (25*N+99)//100, (36*N+99)//100}):
                if P%l:
                    continue
                H, table = rows(N,l,h,0)
                low, badf, bad1, tested = project(l,N,H,table)
                trials += tested
                high = upper_values(N,l,P,M,table)
                assert (low,high) == by_start(l,N,H,table,M)
                U = max((n for n,v in high.items() if v>=M),default=0)
                count += 1
                if badf != low:
                    mistaken += 1
                    ex1 = ex1 or (N,l,h,low,badf)
                if bad1 != low:
                    witness += 1
                    ex2 = ex2 or (N,l,h,low,bad1)
                if N-l <= 15:
                    e, upper, first_unit, k, kn = all_words(l,N,P,M)
                    masses += k
                    nont += kn
                    assert (low,high) == (e,upper)
                    checks += 1
                    if first_unit <= N:
                        covers += 1
                        assert low<=first_unit<=U
                    if U and low>U:
                        empty += 1
                        assert first_unit>N
    print("threshold trials",count,"whole-mask combinations",trials,"T and all V values agree")
    print("full site enumeration",checks,"exact covers",covers,"positive U and T > U",empty)
    print("ignoring first selected retained site",mistaken,ex1)
    print("stepping only one site",witness,ex2)
    print("grid masses with a cover across those trials",masses,"with an earlier start",nont)
    assert mistaken and witness and empty and nont


if __name__ == "__main__":
    main()
