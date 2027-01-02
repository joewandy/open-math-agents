"""Directed estimates of a switched prime-pair sum on one G41 sample.

Input is a fixed table. All numerical enclosures use integer arithmetic.
The analytic distribution and residue estimates are separate paper arguments.
"""

import json
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from math import comb, factorial, prod
from pathlib import Path
from runpy import run_path

S = 10**24


def up(a, b):
    return -(-a // b)


def show(name, num):
    print(name, "up in 1e-12", -(-num * 10**12 // 1))


def multiplicity(items):
    return prod(factorial(x) for x in Counter(items).values())


def unique(pairs):
    assert len(dict(pairs)) == len(pairs)
    return dict(pairs)


data = Path("/src/g41/direct/checks/marks.json").read_bytes()
print("marks", sha256(data).hexdigest())
N, z, b, h, cap, unit, raw = json.loads(data, parse_float=Q, object_pairs_hook=unique)
assert __debug__
assert (N, z, b, h, unit) == (65, 4, Q(".474"), Q("4.22"), 10**8)
coeff = {tuple(int(t) for t in v.split(",")) if v else (): c for v, c in raw.items()}
assert coeff[()] == unit and len(coeff) == len(raw)
for key, c in coeff.items():
    assert (
        tuple(sorted(key)) == key
        and all(z <= i < cap <= N for i in key)
        and len(key) <= 5
    )
    assert sum(key) + len(key) + z <= b * N and 0 < abs(c) <= unit and type(c) is int
print("marks by number of slots", sorted(Counter(map(len, coeff)).items()))
assert Q(".025") + b + 8197 * Q(1, 10**8) + Q(".00001") < Q(".4993")
assert Q(".025") + 2 * Q(".237") + Q(".00001") < Q(".4993")

# Normalization via Survival, transporting the product by the reciprocal
# prime sum over a single interval. All z in formulas are in units 1/N.
lam_lo = Q("11.790649154902") * N / (21 * z)
lam_hi = Q("11.790649154907") * N / (21 * z)
sieve = run_path("/src/g41/bias/checks/pivot.py")
K = 512
GRID = 640


def log_interval(i):
    x = Q(1, 2 * i + 1)
    val = 2 * sum(x**j / j for j in range(1, 10, 2))
    err = 2 * x**11 / (11 * (1 - x * x)) + Q(1, 10**100)
    return (val - err) * S // 1, -(-(val + err) * S // 1)


# Exact convolution by base 2^(8*WIDTH) packing, rounding each
# convolution up to multiples of 1/S.
WIDTH = 24
radix = 1 << (8 * WIDTH)
assert 4 * S**2 < radix


def packed(xs):
    return int.from_bytes(b"".join(x.to_bytes(WIDTH, "little") for x in xs), "little")


@cache
def grid(i):
    cells = [log_interval(j) for j in range(i * K, (i + 1) * K)]
    lo, hi = (sum(row) for row in zip(*cells, strict=True))
    assert 0 < lo <= hi < S
    return lo, hi, packed(y for _, y in cells)


@cache
def conv(u):
    if not u:
        return (S,)
    v = conv(u[:-1])
    assert sum(v) <= S
    raw = (packed(v) * grid(u[-1])[2]).to_bytes(WIDTH * (len(v) + K - 1), "little")
    return tuple(
        up(int.from_bytes(raw[i : i + WIDTH], "little"), S)
        for i in range(0, len(raw), WIDTH)
    )


def evaluate():
    errs = [defaultdict(int) for _ in range(2)]
    lo = hi = total = Q(0)
    for mark, c in coeff.items():
        den = unit * multiplicity(mark)
        q = Q(c, den * S ** len(mark))
        a = lam_lo * q * prod(grid(i)[0] for i in mark)
        d = lam_hi * q * prod(grid(i)[1] for i in mark)
        lo += min(a, d)
        hi += max(a, d)
        total += abs(d)
        j0 = sum(mark) * K + len(mark)
        price = lam_hi * abs(c) / den
        for a, w in enumerate(conv(mark)):
            errs[c < 0][a + j0] += up(price.numerator * w, price.denominator)
    assert total < 22 and max(map(max, errs)) <= K * (b * N - z)
    V = sieve["SCALE"]
    U, L = sieve["table"](1, GRID, 55)
    err = 0
    for out, cost in zip(errs, [U, L], strict=True):
        for j, w in out.items():
            i = GRID * (b * N - Q(j, K)) // z
            assert i >= GRID and 0 <= cost[i] < 3 * V
            err += w * cost[i]
    err = Q(err, S * V)
    show("absolute volume including survival", total)
    show("signed complete cycle", hi)
    show("upper error", err)
    delta = Q(2, 10**7) * 22 + Q(1, 10**8)
    show("price after transfer", hi + err + delta)
    return hi + err + delta


def profiles(r, s, m=z):
    if r == 1:
        if s >= m:
            yield (s,)
        return
    for i in range(m, s // r + 1):
        for rest in profiles(r - 1, s - i, i):
            yield (i,) + rest


prefix = {y[:j] for y in coeff for j in range(1, len(y) + 1)}


def point(x):
    d = {(): 1}
    for i in x:
        for y, v in tuple(d.items()):
            if y + (i,) in prefix:
                d[y + (i,)] = d.get(y + (i,), 0) + v
    return sum(v * coeff.get(y, 0) for y, v in d.items())


def profiles_price():
    num = [0, 0]
    losses = defaultdict(int)
    counts = [0, 0]
    pos = defaultdict(int)
    for r in range(2, N // z + 1):
        for j in range(r):
            slic = sum((-1) ** i * comb(r, i) * (j - i) ** (r - 1) for i in range(j))
            assert 0 <= slic <= factorial(r - 1)
            orderings = 0
            for x in profiles(r, N - j):
                m = multiplicity(x)
                num[j > 0] += 1
                orderings += factorial(r) // m
                E = point(x)
                if not E:
                    continue
                assert abs(E) <= unit * 2**r
                if E > 0:
                    # Lower integral at the shifted barycenter. Jensen on the cube slice.
                    eps = 10**30
                    vol = max(0, slic * eps - N * factorial(r - 1))
                    pos[r] += (
                        S
                        * N
                        * E
                        * vol
                        * r**r
                        * eps ** (r - 1)
                        // (
                            factorial(r - 1)
                            * m
                            * unit
                            * prod((i * r + j) * eps + N for i in x)
                        )
                    )
                    continue
                counts[j > 0] += 1
                p = [1]
                for a in x:
                    p.append(0)
                    for i in range(len(p) - 1, 0, -1):
                        p[i] = (a + 1) * p[i] + a * p[i - 1]
                    p[0] *= a + 1
                # Convexity envelopes the density, symmetry averages the
                # vertices. The 1e-30 term permits a slight upward change of total.
                t = -E * S * N * p[j]
                d = unit * m * comb(r, j) * prod(a * (a + 1) for a in x)
                losses[r] += up(t * slic, d * factorial(r - 1)) + up(N * t, 10**30 * d)
            expected = comb(N - j - r * z + r - 1, r - 1) if N - j >= r * z else 0
            assert orderings == expected
    print("profiles boundary/interior", num, "negative", counts)
    for r in range(2, N // z + 1):
        print(
            "slots",
            r,
            "negative up",
            up(losses[r] * 10**12, S),
            "positive down",
            pos[r] * 10**12 // S,
        )
    neg = Q(sum(losses.values()), S)
    show("reverse price", neg)
    two_three = Q(pos[2] + pos[3], S)
    all_positive = Q(sum(pos.values()), S)
    assert two_three - Q(1, 10**8) > Q("2.44073")
    assert all_positive - Q(1, 10**8) > Q("2.66619")
    print(
        "positive composite integrals down in 1e-12 (2-3, all)",
        two_three * 10**12 // 1,
        all_positive * 10**12 // 1,
    )
    return neg


mu = evaluate()
nu = profiles_price()
price = mu + h * nu + Q(1, 10**6)
show("pair multiplier", price)
T = Q("35.0834264")
r = T / (11 * Q(".99999"))
M = 1 + price * r
show("J/H", M)
print("payment lower in 1e-12", (29 - M) * 10**12 // 210)
show("extra per hit to remove for projection", M - Q("11.851648"))
show(
    "required composite lower bound per ordered pair", price - (Q("11.851648") - 1) / r
)

assert mu < Q("3.95103")
assert nu < Q(".04242206") and h * nu + Q(1, 10**6) < Q(".179023")
assert price < Q("4.130052") and M < Q("14.172528")
lo = Q("35.0834257")
U = Q("3.95103") + Q(".179023")
assert 1 + U * r < Q("14.17254")
assert (28 - U * r) / 210 > Q(".0706069")
assert 1 + (U - Q(".728")) * r < Q("11.851648")
assert 1 + (U - Q(".772")) * r < 23 - 396 * Q("1.00001") / (lo * Q(".99999"))
for mass, ratio in [(Q("2.44073"), Q(".952")), (Q("2.66619"), Q(".871"))]:
    show(
        "sufficient average on scores worth at least " + str(mass) + " per hit",
        Q(".728") * r / mass,
    )
    assert ratio * mass > Q(".728") * r
# A score threshold summed over ALL groups, without conditioning on primality
h0 = lo * Q(".99999")
allow = (25 * h0 - 300 * Q("1.00001") - U * T * T / 11) / Q("126.5")
assert allow > Q(".908")
print("deficit threshold down in 1e-12", allow * 10**12 // 1)
for count in range(0, 40):
    for b0 in [Q(0), Q(1), Q(3), Q(5), Q(6), Q(7)]:
        penalty = max([Q(0)] + [26 * c - c * c - 100 - c * b0 for c in range(10, 14)])
        assert count**2 + count * b0 >= 26 * count - 100 * int(count > 0) - penalty
        assert penalty <= Q("11.5") * max(6 - b0, 0)
# Whole switched sum with the composite credit removed, via the exact identity
# in Switching.lean. Keep dependence on T in the mean.
mean = Q(".999998") * Q("2.49008")
tail = Q("5.221") * Q(".0000245")
lower_edge = Q("1.0002") * Q(".04468") + Q("3.221") * Q(".00524")
all_net = (U - mean + tail) * r + Q(".000001")
mid_net = all_net + lower_edge * r
show("4 through 106 less composite credit, per hit", all_net)
show("same, excluding the charged edge", mid_net)
print("PASS under the stated analytic inputs")
