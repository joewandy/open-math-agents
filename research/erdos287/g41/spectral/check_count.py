"""Exhaustive small cases for Count.md. Run with bash g41/verify.sh --quick."""
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as Fr
from itertools import product
from math import ceil, floor, gcd, isqrt


@dataclass(frozen=True)
class Case:
    name: str
    A: int | Fr
    B: int | Fr
    b: int
    Q: int | Fr
    q: int
    h: int  # q'
    t: int = 1
    u: int = 1  # t'
    alpha: int = 1
    J: int | Fr = 1
    R: int | Fr = 1
    D: int | Fr = 1
    F: int | Fr = 1


def direct_sides(a, d, b, q, t, z, X, Y):
    """Enumerate (1) literally, using one common rotation per side."""
    c = a*d*b
    for i in range(q):
        target = q*t*z + i*c
        rows = [[x for x in range(-X, X+1) if (x-target) % (q*v*b) == 0] for v in (a, d)]
        for x, y in product(*rows):
            if abs(x-y) <= Y:
                yield x, y, i


def direct(a, d, p, X, Y):
    c = a*d*p.b
    out = defaultdict(set)
    for z in range(c):
        if gcd(z, c) != 1:
            continue
        r = direct_sides(a, d, p.b, p.q, p.alpha*p.t, z, X, Y)
        zstar = next(v for v in range(c) if (v*z) % c == 1 % c)
        s = direct_sides(a, d, p.b, p.h, p.alpha*p.u, zstar, X, Y)
        for (r1, r2, i), (s1, s2, j) in product(r, s):
            assert all((r1, s1, r2, s2))
            out[r1, s1, r2, s2].add((z, i, j))
    return out


def signed_pairs(n, X):
    for a in range(1, isqrt(abs(n))+1):
        if n % a == 0 and abs(n//a) <= X:
            for r in {a, -a, abs(n//a), -abs(n//a)}:
                yield r, n//r


def first_pairs(X, b, E):
    vals = range(-X*X+(E+X*X)%b, X*X+1, b)
    pairs = {(r, s) for n in vals if n for r, s in signed_pairs(n, X)}
    assert pairs == {(r, s) for r, s in product(range(-X, X+1), repeat=2) if r*s and (r*s-E)%b == 0}
    return pairs


def rotation(a, d, b, q, x, y, base):
    # Solve the two congruences separately for the rotation, requiring equality.
    if (x-base)%(a*b) or (y-base)%(d*b):
        return None
    i = ((x-base)//(a*b) * pow(d, -1, q)) % q
    j = ((y-base)//(d*b) * pow(a, -1, q)) % q
    return i if i == j else None


def from_restrictions(a, d, p, first, X, Y, E, m, stats):
    """Generate representatives by (3), then recover all admissible lifts."""
    b, q, h = p.b, p.q, p.h
    c, g = a*d*b, gcd(a, d)
    K, L = q*p.alpha*p.t, h*p.alpha*p.u
    fibres = defaultdict(list)
    for z in range(c):  # Initially allow nonunits, as in the proof's upper bound.
        fibres[K*z%(a*b), K*z%(d*b)].append(z)
    bound = g*gcd(K, c//g)
    assert {len(v) for v in fibres.values()} == {bound}
    assert bound <= 2*g*abs(p.alpha)*p.F*gcd(q, b)
    offsets = []
    for modulus in (q, h):
        step = modulus*b*g
        limit = Y//step
        offsets.append(range(-limit*step, limit*step+1, step))
    assert len(offsets[0])*len(offsets[1]) <= 9*p.D**2*m**2/g**2
    out = defaultdict(set)
    for r, s in first:
        if (r*s-E)%(a*b):
            continue
        for dr, ds in product(*offsets):
            x, y = r+dr, s+ds
            if not x*y or max(abs(x), abs(y)) > X or (x*y-E)%(d*b):
                continue
            stats['restriction_keys'] += 1
            for z in fibres.get((r%(a*b), x%(d*b)), ()):
                if gcd(z, c) != 1:
                    continue
                i = rotation(a, d, b, q, r, x, K*z)
                j = rotation(a, d, b, h, s, y, L*pow(z, -1, c))
                if i is not None and j is not None:
                    out[r, s, x, y].add((z, i, j))
    return out


def challenge(p, a, d, exact, stats, X, Y, E):
    if p.name == 'split' and (a, d) == (3, 5):
        # Mutate (1) so r1 and r2 have independent rotations, with z = z* = 1.
        c = a*d*p.b
        r, s, x, y = -10, 1, -8, 1
        assert max(map(abs, (r, s, x, y))) <= X and max(abs(x-r), abs(y-s)) <= Y
        for v, rv, sv, i in ((a, r, s, 0), (d, x, y, 1)):
            assert (rv - p.q*p.alpha*p.t - i*c) % (p.q*v*p.b) == 0
            assert (sv - p.h*p.alpha*p.u) % (p.h*v*p.b) == 0
            assert (rv*sv - E) % (v*p.b) == 0
        assert (x-r) % (p.q*p.b*gcd(a, d)) != 0
        assert (r, s, x, y) not in exact
        stats['split_fails'] += 1
    if p.name == 'lifts' and (a, d) == (3, 3):
        lifts = exact[5, 5, 5, 5]
        # Deleting either gcd factor from the final lift bound gives too few.
        weakened = 2*abs(p.alpha)*p.F*max(gcd(a, d), gcd(p.q, p.b))
        assert len(lifts) == 12 > weakened
        stats['repeated_lifts'] += len(lifts)


def check(p, stats):
    A, B, Q, b, q, h = p.A, p.B, p.Q, p.b, p.q, p.h
    assert min(A, B, Q, p.F, p.D, p.R, p.J) >= 1 and p.J <= A and B <= b <= 2*B
    assert Q <= q <= 2*Q and Q <= h <= 2*Q and 0 < abs(p.t) <= 2*p.F and 0 < abs(p.u) <= 2*p.F
    assert p.alpha and 4*Q*p.F*abs(p.alpha) < A*B
    m = Fr(A)/p.J
    X, Y = floor(p.D*B*Q*m*p.R), floor(p.D*B*Q*m)
    E = q*h*p.alpha**2*p.t*p.u
    first = first_pairs(X, b, E)
    factors = [a for a in range(ceil(A), floor(2*A)+1) if gcd(a, q*h) == 1]
    counts = [0]*4
    for a, d in product(factors, repeat=2):
        if gcd(a, d) > m:
            continue
        exact = direct(a, d, p, X, Y)
        recovered = from_restrictions(a, d, p, first, X, Y, E, m, stats)
        assert exact == recovered, (p.name, a, d, len(exact), len(recovered))
        challenge(p, a, d, exact, stats, X, Y, E)
        stats['factor_pairs'] += 1
        stats['exact_keys'] += len(exact)
        for (r, s, x, y), lifts in exact.items():
            n = len(lifts)
            assert len({z for z, i, j in lifts}) == n
            counts[(r*s == E)+2*(x*y == E)] += n
            stats['equal_factors'] += n*(a == d)
            stats['distinct_shared_factor'] += n*(a != d and gcd(a, d) > 1)
            stats['negative_product'] += n*(min(r*s, x*y) < 0)
            stats['negative_E'] += n*(E < 0)
            stats['zero_offsets'] += n*(r == x and s == y)
            for z, i, j in lifts:
                stats['principal_both'] += (i == j == 0)
                stats['nonzero_nonunit_i'] += (i != 0 and gcd(i, q) > 1)
                stats['nonzero_nonunit_j'] += (j != 0 and gcd(j, h) > 1)
    assert sum(counts)
    print(p.name, counts)
    return counts


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    cases = [
        Case('base', 5, 1, 1, 1, 1, 1, R=2),
        Case('split', 3, 2, 2, 1, 2, 1, R=2),
        Case('lifts', 3, 5, 5, 3, 5, 5),
        Case('composite', 3, 3, 4, 2, 4, 4, -2, 2, R=2),
        Case('fractional', Fr(9, 2), Fr(7, 2), 4, Fr(3, 2), 2, 3,
             u=-2, alpha=-2, J=Fr(5, 2), R=Fr(5, 4), D=Fr(7, 4)),
        Case('tight', 5, 1, 2, 1, 1, 2, -2, -2, J=5, R=4),
        Case('mixed', 4, 4, 4, 3, 4, 6, 2, -2, J=2),
    ]
    stats = Counter()
    print('Tuples by exact products [neither, first only, second only, both]')
    totals = [sum(column) for column in zip(*(check(p, stats) for p in cases))]
    assert min(totals) > 0 and min(stats.values()) > 0
    assert stats['split_fails'] == 1 and stats['repeated_lifts'] == 12
    assert stats['restriction_keys'] > stats['exact_keys']
    print('PASS', totals, sum(totals), dict(stats))
