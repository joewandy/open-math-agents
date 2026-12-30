"""Finite checks for G26. Run inside the project sandbox with assertions on."""
from collections import Counter
from fractions import Fraction
from functools import cache
from hashlib import sha256
from itertools import combinations, pairwise, product
from math import gcd, lcm, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PRIMES = (2, 3, 5, 7, 11, 13, 17)


def mass(s):
    return sum(Fraction(1, i) for i in s)


def pinned(name, digest):
    paths = {'g23/abundance/examples.txt': 'g26/examples.txt', 'g25/list.txt': 'evidence/g25/list.txt'}
    data = (ROOT / paths[name]).read_bytes()
    assert sha256(data).hexdigest() == digest
    print(name, digest)
    return data.decode()


def det(rows):
    """Bareiss elimination with row swaps and exact divisions."""
    a = [row[:] for row in rows]
    sign = previous = 1
    for k in range(len(a)):
        if not a[k][k]:
            pivot = next((j for j in range(k + 1, len(a)) if a[j][k]), None)
            if pivot is None:
                return 0
            a[k], a[pivot] = a[pivot], a[k]
            sign *= -1
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                d = a[i][j]*a[k][k] - a[i][k]*a[k][j]
                a[i][j], rem = divmod(d, previous)
                assert rem == 0
        previous = a[k][k]
    return sign * previous


def rank(rows, p):
    basis = {}
    for row in rows:
        v = [z % p for z in row]
        for j in range(len(v)):
            c = v[j]
            if c:
                if j not in basis:
                    inv = pow(c, -1, p)
                    basis[j] = [(inv*r) % p for r in v]
                    break
                v = [(a-c*b) % p for a, b in zip(v, basis[j])]
    return len(basis)


def coefficients(b):
    # Ascending coefficients of the monic polynomial with roots -b_i.
    co = [1]
    for n in b:
        co = [n*x+y for x, y in zip(co+[0], [0]+co)]
    return co


@cache
def shifted(b):
    n = len(b)
    a = coefficients(b)
    c = coefficients(k+1 for k in b)
    syl = [[0]*i + row + [0]*(n-i-1) for row in (a, c) for i in range(n)]
    squares = [(j-i)**2 for i, j in combinations(b, 2)]
    D, V = prod(x-1 for x in squares), prod(squares)
    assert abs(det(syl)) == D
    ratio = Fraction(D, V)
    if D:
        # The Cauchy matrix 1/(1+i-j) has determinant V/D. Clear rows separately.
        scales = [lcm(*(abs(1+i-j) for j in b)) for i in b]
        mat = [[scale//(1+i-j) for j in b] for i, scale in zip(b, scales)]
        assert Fraction(det(mat), prod(scales))*ratio == 1
    for p in PRIMES:
        left = Counter(i % p for i in b)
        right = Counter((i+1) % p for i in b)
        loss = 2*n-rank(syl, p)
        assert loss == sum((left & right).values())
        assert (D % p == 0) == (loss > 0)
        assert D % p**loss == 0
    return D, ratio, Fraction(a[1] if n else 0, a[0])


def weighted(s, L):
    u = [sum(L//k for k in s if k % 3 == j) for j in range(3)]
    g = gcd(L, *u)
    legs = [gcd(L, x) for x in u]
    diffs = [gcd(L, x-y) for x, y in combinations(u, 2)]
    assert g == gcd(*legs)
    assert L//g == lcm(*(Fraction(x, L).denominator for x in u))
    assert all(t % g == 0 for t in diffs)
    if sum(u) == L:
        # Primitive products divide twice the remaining modulus jointly.
        for group in (legs, diffs):
            assert all(gcd(a,b) == g for a,b in combinations(group, 2))
        X, Y = prod(legs)//g**3, prod(diffs)//g**3
        assert L//g % X == L//g % Y == 0
        assert 2 % gcd(X, Y) == 0 and (2*L//g) % (X*Y) == 0
    return u, g, prod(diffs)


def cover_terms(m, M, L):
    # Expand F sparsely, with mask bits retaining distinct y monomials.
    ends_in, ends_out = {1 << m: L//m}, {}
    for i in range(m+1, M+1):
        pick = {mask | (1 << i): w + L//i for mask,w in (ends_in | ends_out).items()}
        ends_in, ends_out = pick, ends_in
    return ends_in


def local_checks(u, L, M, counts):
    W = sum(u)
    all_full = True
    all_first = True
    for p in PRIMES:
        if p > M:
            break
        # Recover the low digits by adding the three partial sums with carries.
        parts = u[:]
        q, carry, residue = 1, 0, 0
        while q*p <= M:
            carry, digit = divmod(carry + sum(x % p for x in parts), p)
            residue += q*digit
            parts = [x//p for x in parts]
            q *= p
            assert residue == W % q
            assert W == residue + q*(sum(parts)+carry)
            counts['prime_power_tests'] += 1
            counts['prime_power_wrong_passes'] += residue == 0 and W != L
        all_full &= residue == 0
        all_first &= residue % p == 0
    assert all_full == (W % L == 0)
    counts['first_digits_wrong_passes'] += all_first and W != L
    counts['full_digits_wrong_passes'] += all_full and W != L


def exhaustive():
    counts = Counter()
    exact_sets = set()
    for m, M in combinations(range(2,16), 2):
        counts['intervals'] += 1
        L = lcm(*range(1,M+1))
        H = mass(range(m,M+1))
        direct = {}
        for bits in product((False,True), repeat=M-m-1):
            s = (m, *(i for i,v in enumerate(bits, m+1) if v), M)
            b = tuple(i for i,v in enumerate(bits, m+1) if not v)
            counts['sets'] += 1
            R = mass(s)
            misses = sum(max(j-i-2,0) for i,j in pairwise(s))
            D, ratio, derivative = shifted(b)
            assert derivative == H-R
            assert bool(D) == bool(ratio) == (misses == 0)
            u, g, d = weighted(s, L)
            assert sum(u) == R*L
            counts['exact'] += R == 1
            counts['one_miss'] += misses == 1
            counts['cover'] += misses == 0
            counts['exact_cover'] += R == 1 and not misses
            counts['joint_nontrivial'] += g > 1
            counts['difference_extra'] += d > g**3
            if R == 1:
                exact_sets.add(s)
            if s in ((2,3,6), (2,4,6)):
                target = (1,1,0) if s == (2,3,6) else (Fraction(11,12),0,3)
                assert (R, misses, D) == target
                print(f"S={s} mass={R} misses={misses} D={D} D/V={ratio} u={u} g={g} d={d}")
            if not misses:
                direct[sum(1 << i for i in s)] = sum(u)
                local_checks(u,L,M,counts)
        poly = cover_terms(m,M,L)
        assert poly == direct
        counts['coefficient_terms'] += sum(w == L for w in poly.values())
        counts['exponent_collisions'] += len(poly) - len(set(poly.values()))
    assert counts['sets'] == 2**14 - 1 - 14
    assert counts['exact'] == len(exact_sets)
    assert counts['exact_cover'] == counts['coefficient_terms'] == 0
    print('Small endpoint-preserving sets', dict(sorted(counts.items())))
    print('Distinct omitted sets checked', shifted.cache_info().currsize, 'rank primes', PRIMES)
    print('All exact lists through 15', sorted(exact_sets))


def exact_by_omissions(m, M):
    # Solve for the excess mass to omit. Group by largest prime power
    # so the lcm of the remaining terms supplies a divisibility test.
    largest = {k:1 for k in range(m,M+1)}
    for p in range(2,M+1):
        if any(p % q == 0 for q in range(2,p)):
            continue
        power = p
        while power <= M:
            for k in largest:
                if k % power == 0:
                    largest[k] = max(largest[k], power)
            power *= p
    ordered = sorted(largest, key=lambda k: (largest[k], k))
    L = lcm(*ordered)
    pref = [1]
    available = [0]
    for k in ordered:
        pref.append(lcm(pref[-1], k))
        available.append(available[-1] + L//k)

    def walk(i, deficit, omitted):
        if not deficit:
            yield tuple(k for k in largest if k not in omitted)
            return
        if not (0 < deficit <= available[i]) or deficit % (L//pref[i]):
            return
        k = ordered[i-1]
        yield from walk(i-1, deficit-L//k, omitted+(k,))
        yield from walk(i-1, deficit, omitted)

    yield from walk(len(ordered), available[-1]-L, ())


def historical():
    original = pinned('g23/abundance/examples.txt',
                      'e329d0dd948a3c12a1edfcce5e1da7037d45d0df768b1540bfb7f729e974d389')
    for m,M in [(2,6),(6,30),(18,108),(20,115)]:
        L = lcm(*range(1,M+1))
        sets = list(exact_by_omissions(m,M))
        assert len(sets) == len(set(sets))
        both = 0
        masks = Counter()
        G, Delta = [], []
        for s in sets:
            assert mass(s) == 1
            both += m in s and M in s
            masks[frozenset(i for i in range(m,M) if i not in s and i+1 not in s)] += 1
            _, g, d = weighted(s,L)
            G.append(g)
            Delta.append(d)
        minimum = min(map(len,masks))
        optimum = [k for k in masks if len(k)==minimum]
        minimal = sum(not any(x<k for x in masks) for k in masks)
        mod3 = sum(c for k,c in masks.items() if all(i%3 != 2 for i in k))
        report = (f'I=[{m},{M}] sets={len(sets)} both ends={both} min misses={minimum} '
                  f'optimum sets={sum(masks[k] for k in optimum)} optimum masks={len(optimum)} '
                  f'minimal masks={minimal} starts 2 mod 3 covered={mod3}')
        assert report in original.splitlines()
        print(report, f'distinct weights g={len(set(G))} d={len(set(Delta))}')
    data = pinned('g25/list.txt',
                  '1a22d06d790c93df306b55124fa7cd9ab652802a02e79d0378c40c3196a586b4')
    s = tuple(map(int, data.split()))
    p, q = 5429904253440779869610917961147, 5366341359385390939544794227949
    e = 8317829107047355956294431053321
    assert len(s) == 354 and s == tuple(sorted(set(s))) and (s[0],s[-1]) == (2,73*q)
    assert mass(s) == 1
    # On this enormous interval the selected-denominator lcm is sufficient.
    L = lcm(*s)
    u, g, d = weighted(s,L)
    assert sum(u) == L
    for r in (44*p+1,42*q+1):
        assert r not in s and r-1 in s and r+1 in s
    assert 31*q+1 == 20*e and 31*q not in s and 31*q+1 not in s
    gaps = [j-i for i,j in pairwise(s)]
    misses = sum(max(k-2,0) for k in gaps)
    assert misses == s[-1]-s[0]-2*len(s)+2+gaps.count(1)
    print(f'G25 n={len(s)} mass=1 min={s[0]} max={s[-1]} missed pairs={misses} '
          f'checked missed pair={31*q},{31*q+1} selected-lcm decimal digits={len(str(L))}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('The checks require assertions')
    exhaustive()
    historical()
