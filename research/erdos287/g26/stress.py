"""Independent arithmetic stress tests. Does not assume an exact cover exists."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb, isqrt, lcm, prod

if not __debug__:
    raise RuntimeError("Assertions required")


def valuation(z, p):
    assert z
    v = 0
    while z % p == 0:
        z //= p
        v += 1
    return v


def powers(M):
    for p in range(2, M+1):
        if all(p % a for a in range(2, isqrt(p)+1)):
            q = p
            while q <= M:
                yield p, q
                q *= p


def rank(pairs, p):
    # Sparse elimination using row supports, independent of the arithmetic grouping.
    rows, basis = defaultdict(dict), {}
    for i, j in pairs:
        rows[i][j] = 1
    for row in rows.values():
        while row:
            col = min(row)
            a = row[col]
            if col not in basis:
                inv = pow(a, -1, p)
                basis[col] = {k: c*inv % p for k, c in row.items()}
                break
            for k, c in basis[col].items():
                z = (row.get(k, 0) - a*c) % p
                if z:
                    row[k] = z
                else:
                    row.pop(k, None)
    return len(basis)


def cuts(covers, weights, L, stats):
    for i in range(1, len(weights)):
        parts = [(s[:i], s[i:], tot, sum(a*b for a,b in zip(s[:i], weights)))
                 for s,tot in covers]
        for target in [None, *sorted({t for _,t in covers}), L]:
            # All slices at attained exponents exercise nonempty examples too.
            entries, kinds = [], defaultdict(set)
            for x, y, w, a in parts:
                if target is None or w == target:
                    entries.append((x, (y,w)))
                    kinds[a].add((x[-1],y[0]))
            predicted = sum(1 + int({(0,1),(1,0)} <= edges)
                            for edges in kinds.values())
            for p in (2, 3, 5):
                assert rank(entries, p) == predicted
            stats['cut_matrices'] += 1
            stats['rank_two_blocks'] += sum({(0,1),(1,0)} <= e for e in kinds.values())


def arithmetic():
    stats = Counter()
    for M in range(3, 16):
        L = lcm(*range(1, M+1))
        qs = list(powers(M))
        for m in range(2, M):
            sites = range(m, M+1)
            weights = [L//s for s in sites]
            H = sum(weights)
            covers = []
            for interior in product((0,1), repeat=M-m-1):
                mask = (1,*interior,1)
                if any(x == y == 0 for x,y in zip(mask,mask[1:])):
                    continue
                B = [i for i,taken in zip(sites,mask) if not taken]
                k = len(B)
                W = H - sum(L//b for b in B)
                assert 2*W > H >= W
                covers.append((mask, W))
                sq = [(b-a)**2 for a,b in combinations(B, 2)]
                D, V = prod(x-1 for x in sq), prod(sq)
                assert 0 < D <= V <= D*2**max(0,k-1)
                num, den = 1, 1
                valuations = Counter()
                for p,q in qs:
                    n = Counter(b%q for b in B)
                    energy2 = sum((n[r]-n[(r+1)%q])**2 for r in range(q))
                    assert energy2 % 2 == 0
                    valuations[p] += sum(n[r]*n[(r+1)%q] for r in range(q))
                    den *= p**(energy2//2)
                    num *= p**k
                    count = M//q - (m-1)//q
                    assert max(n[1], n[q-1]) <= count - n[0]
                    e0 = (n[0]-n[1])**2 + (n[0]-n[q-1])**2
                    assert 2*max(2*n[0]-count,0)**2 <= e0 <= energy2
                    assert e0 <= (M//q+1)*(2*n[0]+n[1]+n[q-1])
                    if q*p > M and W % q == 0:
                        keep = [b for b in B if b%p == 0]
                        W2 = H - sum(L//b for b in keep)
                        assert W2 % q == 0
                        assert prod((b-a)**2-1 for a,b in combinations(keep,2)) % p
                        stats['row_preserving_fills'] += 1
                        stats['strict_fills'] += W2 > W
                    stats['energy_terms'] += 1
                assert num == L**k and D*den == V*num
                assert D == prod(p**v for p,v in valuations.items())
                stats['covers'] += 1
            if L <= H < 2*L:
                assert len({W for _,W in covers}) == len({W%L for _,W in covers})
                assert all((W%L == 0) == (W == L) for _,W in covers)
                stats['target_intervals'] += 1
            cuts(covers, weights, L, stats)
    assert stats['covers'] == 2553
    print('B and D exact cover-mask checks', dict(sorted(stats.items())))

def toggles():
    # Conditional cube arithmetic on formal totals, independent of cover existence.
    stats = Counter()
    for M in range(6,26):
        L = lcm(*range(1,M+1))
        primes = [p for p,q in powers(M) if p==q and M < 2*p and p<M]
        steps = [L//p for p in primes]
        W = {bits:L+sum(b*a for b,a in zip(bits,steps))
             for bits in product((0,1), repeat=len(steps))}
        assert len(set(W.values())) == 2**len(steps)
        for p in primes:
            assert all((w%p != 0) == bool(bits[primes.index(p)]) for bits,w in W.items())
        def diff(f):
            return sum((-1)**sum(bits)*f(w) for bits,w in W.items())
        assert diff(lambda w: int(w==L)) == 1
        for degree in range(2*len(steps)+2):
            y = diff(lambda w:w**degree)
            assert y % prod(steps) == 0
            assert (y==0) == (degree < len(steps))
        for ell in (2,3,5,7,11):
            order = sum(ell**valuation(a,ell) for a in steps)
            for j in range(order+1):
                assert (diff(lambda w:comb(w,j)) % ell == 0) == (j<order)
                stats['jet_coefficients'] += 1
            stats['orders'] += 1
        stats['cubes'] += 1
        stats['points'] += len(W)
    print('D synthetic totals only', dict(sorted(stats.items())))


def weights():
    stats = Counter()
    for k in range(2, 13):
        costs = [Fraction(1, a*(a+1)) for a in range(3,3+4*k,4)]
        values = {sum(sub) for sub in combinations(costs,k//2)}
        assert len(values) >= (k//2)*(k-k//2)+1
        stats['chains_tested_by_class_count'] += 1
    # Artificial multiplicities. Square group sizes allow exact probabilities for
    # exponent 1/2. The pointwise bound sqrt(good/total)>=good/total is squared.
    for groups in [((1,), (2,), (5,)), ((6,10,15,30), (1,)), ((2,3,4,6),(5,7,8,9))]:
        data = [(i,a) for i,g in enumerate(groups) for a in g]
        for n in range(1,5):
            words = [(tuple(i for i,_ in word),prod(a for _,a in word))
                     for word in product(data,repeat=n)]
            sizes = Counter(t for t,_ in words)
            for root in (isqrt, int):
                Z = sum(root(len(g)) for g in groups)
                for p in (2,3,5,7):
                    avg = sum(Fraction(root(len(g)),Z*len(g))*sum(valuation(a,p) for a in g)
                              for g in groups)
                    for b in range(1,1+max(valuation(a,p) for _,a in words)+1):
                        kept = Counter(t for t,a in words if valuation(a,p)<b)
                        loss = Fraction(0)
                        for t,m in sizes.items():
                            j = kept[t]
                            assert 0 <= j <= m and j*m >= j*j
                            if root == isqrt:
                                assert root(m)**2 == m
                            loss += Fraction(root(m)*(m-j),m*Z**n)
                        assert b*loss <= n*avg
                        stats['weighted_bounds'] += 1
    print('A sample pair costs and C/E synthetic coefficients', dict(sorted(stats.items())))


arithmetic()
toggles()
weights()
print('PASS')
