"""Exact checks for the two-factor expansion in README.md.

Use bash g41/wide.sh - < g41/pair/shift/check.py from the checkout.
"""

import json
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import gcd
from pathlib import Path


def ceiling(x):
    return -(-x.numerator // x.denominator)


def printed(x):
    a, b = divmod(ceiling(x * 10**10), 10**10)
    return f"{a}.{b:010d}"


def profiles():
    table = Path("/src/g41/direct/checks/marks.json").read_text()
    n, cutoff, _, _, _, scale, marks = json.loads(table)
    assert (n, cutoff, scale, len(marks)) == (65, 4, 10**8, 150)
    assert marks[""] == scale
    assert all(
        4 <= int(index) <= 16 for key in marks if key for index in key.split(",")
    )
    assert 3 * 17 < 65
    intervals = []
    for i in range(4, 17):
        cap = 1 + Q(marks[str(i)], scale)
        assert 0 < cap <= 1
        for j in range(i, 17):
            pair = cap + Q(marks[str(j)] + marks.get(f"{i},{j}", 0), scale)
            assert max(0, pair) <= cap
        intervals.append((Q(i, 65), Q(i + 1, 65), cap))
    intervals.append((Q(17, 65), Y_MAX, Q(1)))
    print("marks:", len(marks), "caps checked for 13 singles and 91 pairs")
    return intervals


def fourth_moments():
    # Count pairs of points in the additive energy of the inverse graph.
    checked = 0
    for p in range(2, 102):
        if any(p % d == 0 for d in range(2, p)):
            continue
        inv = {i: pow(i, -1, p) for i in range(1, p)}
        cells = Counter(
            ((a + b) % p, (inv[a] + inv[b]) % p) for a, b in product(inv, repeat=2)
        )
        assert cells[0, 0] == p - 1
        assert all(v <= 2 for (s, _), v in cells.items() if s)
        assert sum(v * v for v in cells.values()) <= 3 * (p - 1) ** 2
        checked += 1
    print("inverse energy:", checked, "primes through 101")


def local_gram():
    # Three ordinary labels plus omitted i,j. A state is a tuple of slot ids.
    k = 5
    ordinary = tuple(range(k - 2))
    sieve = (k - 2, k - 1, k)
    states = [()] + [(i,) for i in ordinary + sieve] + list(product(ordinary, sieve))
    for prime in [7, 11, 13, 17, 19, 23]:
        gram = Counter()
        for p, u in product(range(prime), repeat=2):
            hits = [(p * u) % prime == r + 1 for r in ordinary] + [
                p == 0,
                u == 0,
                (p * u) % prime == k - 1,
            ]
            vals = [1 - prime * hit for hit in hits]
            row = {
                s: (
                    1
                    if not s
                    else vals[s[0]]
                    if len(s) == 1
                    else vals[s[0]] * vals[s[1]]
                )
                for s in states
            }
            for a, b in combinations_with_replacement(states, 2):
                gram[a, b] += row[a] * row[b]
        for a in states:
            absolute = sum(
                Q(
                    abs(gram[a, b] if (a, b) in gram else gram[b, a]),
                    prime ** (2 + len(a) + len(b)),
                )
                for b in states
            )
            assert (
                absolute
                <= [
                    1 + Q(20 * k, prime * prime),
                    Q(1, prime) + Q(20 * k, prime * prime),
                    Q(20 * k, prime * prime),
                ][len(a)]
            )
    print("Gram rows: 6 primes, 5 labels, 3 sieve slots, overlaps included")


def shifted_products():
    # T_i=2n+1, T_j=2n+3, T_l=2n+5, n=0 mod 6.
    # The modulus 12 on T_i is deliberately not squarefree.
    q = 5
    F = 12
    checked = witnesses = overlaps = 0
    for R, z, s, t in product((1, 7), (1, 11), (1, 13), (1, 13, 17)):
        m = F * q * R * z
        assert gcd(s * t, m) == 1
        b = next(
            a
            for a in range(1, m)
            if a % F == 1 and (a + 2) % (q * z) == 0 and (a + 4) % R == 0
        )
        gamma = b * pow(s * t, -1, m) % m
        assert gcd(gamma, m) == 1
        assert (
            gamma * pow(F * R * z, -2, q) % q
            == -2 * pow(F * F * s * t * (R * z) ** 2, -1, q) % q
        )
        for a, c in product(range(3, 172), range(1, 157)):
            p, u = s * a, t * c
            n = (p * u - 1) // 2
            original = (
                2 * n + 1 == p * u
                and n % 6 == 0
                and (2 * n + 3) % (q * z) == 0
                and (2 * n + 5) % R == 0
            )
            assert original == (a * c % m == gamma)
            checked += 1
            witnesses += original
            overlaps += original and s == t == 13
    assert overlaps and witnesses
    print(
        "shifted congruences:",
        checked,
        "checks,",
        witnesses,
        "hits,",
        overlaps,
        "with shared prime",
    )


Y_MAX = Q(".500001")
Y_MIN = Q(4, 65)
RES = Q(".025")
LEVEL = Q(".99975")
STEP = Q(".401")
LAMBDA = Q(7, 4)
BOOST = Q("1.0001")


def budget(y, Y):
    if y < STEP:
        weight = LAMBDA
        r = (LEVEL - LAMBDA * (Y + RES)) / 2
    else:
        weight = Q(2)
        r = (LEVEL - LAMBDA * Y - Q(3, 2) * RES) * Q(2, 3)
    return weight, r


def exponents():
    assert Y_MAX + 2 * Q(".249") <= Q(".999")
    assert Y_MAX - Q(".001") + 2 * Q(".249") <= Q(".999")
    assert Y_MIN / 2 - Q(".0005") > Q(".03")
    assert budget(Y_MIN, Y_MAX)[1] > Q(".04")
    assert budget(STEP, Y_MAX)[1] > Q(".04")
    rmax = budget(STEP, STEP)[1]
    assert 2 * rmax + 2 * RES < STEP
    assert Y_MAX + LAMBDA * RES + 2 * rmax < Q(".9")
    assert LEVEL + Q(".00001") < Q(".9998")
    assert (1 + Q("1e-8")) ** 2 / (1 - Q("1e-8")) < BOOST
    print(
        "Fourier exponents: main two-frequency error", LEVEL, "q-divisible <", Q(".9")
    )
    print("fourth moment denominator exponent <=", rmax * 2 + 2 * RES, "<", STEP)


def volume(x, y, Y):
    A = x / 2 - Q(".0005")
    B = min(x, Q(".249"))
    C = y
    weight, r = budget(y, Y)
    vol = sum(
        (-1) ** (i + j + k) * max(0, r - i * A - j * B - k * weight * C) ** 3
        for i, j, k in product(range(2), repeat=3)
    ) / (6 * weight)
    assert vol >= Q("1e-6")
    return vol


def graph(intervals):
    # Sum a common upper bound on (dy/y) * max_x cap(x)cap(y)/volume.
    # Integral is rounded upward once per slice. Splitting the x interval
    # across bin edges does not duplicate its total width.
    scale = 10**10
    total = 0
    slices = 256
    for a, b, cl in intervals:
        h = (b - a) / slices
        for n in range(slices):
            y = a + n * h
            upper = max(cx / volume(x, y, y + h) for x, _, cx in intervals)
            total += ceiling(BOOST * cl * upper * h / y * scale)
    assert slices * len(intervals) < 4000
    integral = Q(total, scale)
    assert integral < 3993
    print("graph slices:", slices * len(intervals), "integral upper", printed(integral))
    ratio = Q("2.44073") * Q(".99999")
    cost = Q("2.02") * (integral + Q(".001")) / ratio**2
    assert cost < 1355
    print("graph coefficient in 11W/M^2:", printed(cost), " < 1355")
    print(
        "residual allowance taking epsilon=1e-6:",
        printed(Q("1.078") - Q("1e-6") * 1355),
    )


def corners():
    x = Q(".4999")
    charge = BOOST * (Y_MAX - x) ** 2 / x / volume(x, x, Y_MAX) + Q("1e-12")
    ratio = Q("2.44073") * Q(".99999")
    assert charge < Q(".001245")
    assert charge / ratio**2 < Q(".00021")
    print(
        "extreme corner d^2 upper",
        printed(charge),
        "ratio upper",
        printed(charge / ratio**2),
    )
    # An obstruction for sums of the specific rectangular charges.
    x = Q(".489")
    max_vol = Q(".072") ** 3 / 12
    for y in (Y_MIN, STEP):
        w, r = budget(y, x)
        assert r**3 / (6 * w) < max_vol
    charge_floor = 2 * Q(".011") ** 2 / max_vol
    assert charge_floor > Q("7.78")
    assert charge_floor * Q(".99999") / (Q("2.444032") * Q("1.00001")) ** 2 > Q("1.30")
    print(
        "rectangular upper charges alone on [.489,.50]^2 cost >", Q("7.78"), "per d^2"
    )


if __name__ == "__main__":
    ints = profiles()
    shifted_products()
    fourth_moments()
    local_gram()
    exponents()
    graph(ints)
    corners()
