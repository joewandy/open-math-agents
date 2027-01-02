"""Certify a full upper bound with a signed divisor polynomial on surviving labels.

All price calculations use integers or rational numbers. The coefficient vector
is input data. No optimizer, statistical estimate or joint profile model is used.
"""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import comb, factorial, isqrt, prod
from runpy import run_path

root = "/src/g41/bias/checks/"
marg = run_path(root + "marginal.py")
sieve = run_path(root + "pivot.py")
up = sieve["up"]
parts = marg["parts"]
magnitude = 10**6
raw = [
    295208,
    -271529,
    247849,
    -252497,
    -223230,
    227279,
    -212190,
    197269,
    -194498,
    185428,
    202871,
    -129978,
    -146732,
    153206,
    -150031,
    -165938,
    106299,
    161632,
    -77453,
    -19786,
    -103466,
    105060,
    113876,
    -73168,
    -123087,
    53774,
    -139774,
    86870,
    126831,
    -16233,
    29565,
    69529,
    -26674,
    86771,
    -52032,
    -72380,
    7998,
    -74354,
    34741,
    46960,
    0,
    0,
    0,
    0,
    0,
    0,
]
patterns = [q for i in range(10) for q in parts(i) if 2 * i + len(q) <= 18]
assert len(patterns) == len(raw) == 46
coeff = {q: a for q, a in zip(patterns, raw, strict=True) if a}
assert max(map(abs, raw)) < magnitude and all(
    sum(2 * j + 1 for j in q) <= 18 for q in coeff
)
assert coeff[()] == 295208
terms = [(Counter(q).items(), v) for q, v in coeff.items()]
print("patterns, nonzero", len(patterns), len(terms))


def report(name, lo, hi):
    a = lo * 10**12
    b = hi * 10**12
    print(name, a // 1, -(-b // 1), "units of 1e-12")


# Exact single-label mass bounds via the original continuous integrals.
def profiles(deg):
    density, bounds = marg["density_engine"](deg, marg["low"], marg["high"])
    totals = [[Q(), Q()] for _ in range(6)]
    mesh = marg["MESH"]
    for s in marg["bins"]():
        if bounds(s)[1] <= mesh:
            continue
        counts = Counter(map(marg["index"], s))
        f = marg["score"](counts)
        a = Q(
            sum(v * prod(comb(counts[j], b) for j, b in ind) for ind, v in terms),
            magnitude,
        )
        if len(s) == 1:
            assert a == Q("0.295208")
            lo = hi = Q(1)
        else:
            pol, err = density(s, mesh - 1)
            denom = marg["PRECISION"] * prod(factorial(i) for i in Counter(s).values())
            lo = max(0, Q(mesh * (sum(pol) - err), denom))
            hi = Q(mesh * (sum(pol) + err), denom)
        mark = sum(8 <= j <= 10 for j in s)
        parity = (-1) ** (len(s) + 1) * (1 - mark)
        survives = int(1 not in s)
        for dest, v in zip(
            totals,
            (
                a,
                a * a,
                max(a - f, 0) if len(s) > 1 else 0,
                a * parity,
                survives,
                survives * parity,
            ),
            strict=True,
        ):
            dest[0] += min(lo * v, hi * v)
            dest[1] += max(lo * v, hi * v)
    density.cache_clear()
    bounds.cache_clear()
    return totals


for (lo, hi), name in zip(
    profiles(24),
    ("mean", "square", "overpayment", "variation", "survives", "signed_survives"),
    strict=True,
):
    report(name, lo, hi)
    if name == "mean":
        u = Q(".96752")
        assert lo - Q(1, 10**8) > u
        assert hi + Q(1, 10**8) < Q(".96753")
    if name == "square":
        v = Q(".24136")
        assert hi + Q(1, 10**8) < v
    if name == "overpayment":
        r = Q(".10659")
        assert hi + Q(1, 10**8) < r
    if name == "variation":
        assert 0 < lo < hi < Q(".000801")
    if name == "survives":
        assert lo - Q(1, 10**8) > Q("7.86")
    if name == "signed_survives":
        assert 0 < lo < hi < Q(".000002")

# Logarithmic masses. Split each interval into cells of width 1/(42 P).
P = 100
GRID = 80
UNITS = 10**24
Ylo = Q("11.790649154903")
Yhi = Q("11.790649154906")
assert Q(21, factorial(22)) + Q(1, 10**100) < Q(1, 10**12)


def bands(j):
    return range(max(2, 2 * j - 1) * P, (2 * j + 1) * P)


def logbound(i):
    # log((i+1)/i) = 2 atanh(1/(2i+1)).
    t = Q(1, 2 * i + 1)
    s = 2 * sum(t**q / q for q in range(1, 12, 2))
    e = 2 * t**13 / (13 * (1 - t * t)) + Q(1, 10**100)
    return s * UNITS // 1, -(-(s + e) * UNITS // 1)


cells = {i: logbound(i) for j in range(1, 9) for i in bands(j)}
mass = {
    j: [Q(sum(cells[i][b] for i in bands(j)), UNITS) for b in (0, 1)]
    for j in range(1, 9)
}

pos, neg = defaultdict(int), defaultdict(int)
Mlo = Mhi = Q()
for q, c in coeff.items():
    den = magnitude * prod(factorial(e) for e in Counter(q).values())
    low = Ylo * Q(c, den) * prod(mass[j][0] for j in q)
    high = Yhi * Q(c, den) * prod(mass[j][1] for j in q)
    Mlo += min(low, high)
    Mhi += max(low, high)
    dist = {0: UNITS}
    for j in q:
        conv = defaultdict(int)
        for i in bands(j):
            w = cells[i][1]
            for k, y in dist.items():
                conv[i + 1 + k] += y * w
        dist = {k: up(y, UNITS) for k, y in conv.items()}
    out = pos if c > 0 else neg
    for k, y in dist.items():
        out[k] += up(y * abs(c) * Yhi.numerator, Yhi.denominator * den)
report("cycle", Mlo, Mhi)
keys = sorted(set(pos) | set(neg))
assert max(keys) <= P * 18
absolute = [pos[i] + neg[i] for i in keys]
assert sum(absolute) <= 11 * UNITS
assert 0 < Mlo < Mhi < Q(".96754")
S = sieve["SCALE"]
U, L = sieve["table"](2, GRID, 140)
# Use a maximum over the two signs for the joint comparison.
assert Q(".972") - Q(36, 42) > Q(2, 21)
error2 = [
    max(U[j], L[j])
    for j in [(GRID * (Q(".972") * 21 - Q(i, 2 * P))) // 1 for i in range(36 * P + 1)]
]
assert max(error2) < 10 * S
e2 = Q(
    sum(
        yi * sum(yj * error2[i + j] for j, yj in zip(keys, absolute, strict=True))
        for i, yi in zip(keys, absolute, strict=True)
    ),
    S * UNITS**2,
)
U, L = sieve["table"](1, GRID, 140)
e1 = Q()
for i in keys:
    s = Q(".473") * 21 - Q(i, 2 * P)
    if s < 1:
        assert s > Q(".93")
        eu = (1 + Q(U[GRID], S)) / s - 1
        el = Q(1)
    else:
        j = (s * GRID) // 1
        eu = Q(U[j], S)
        el = Q(L[j], S)
    assert 0 <= eu < 10 and 0 <= el <= 1
    e1 += (pos[i] * eu + neg[i] * el) / UNITS

report("prime mixed error before allowances", e1, e1)
report("two-label error before allowances", e2, e2)
# Include row and residue errors even on the absolute coefficient sum.
e1 += Q(2, 10**7) * 11
e2 += Q(2, 10**7) * 11**2
assert e1 < Q(".0912") and e2 < Q(".0241")
assert Q(".025") + Q(".972") + 4 * 8197 * Q(1, 10**8) < Q(".998")
assert Q(".025") + Q(".473") + 2 * 8197 * Q(1, 10**8) < Q(".499")
# The upper bounds for distinct-label sums are in units of (Kd)^2.
rate = 1 / Q(".99999") ** 2
J = rate * (Q(".96754") + Q(".0912"))
K = rate * (Q(".96754") ** 2 + Q(".0241"))
b = Q(".0135")
tmin, tmax = Q("3.187"), Q("3.194")
mass = Q("1.00001")
assert J > 1
moment = (
    mass
    - 2 * u
    + v / tmin
    + K
    + 2 * b * (Q(".295208") + tmax * (J - 1))
    + b * b * tmax * Q("14.475")
)
q = mass * moment
root_up = Q(1 + isqrt(q * 10**28 // 1), 10**14)
assert root_up**2 >= q
price = Q(".999132") - Q(".99999") + r + (mass - u - b * tmin + root_up) / 2
report("mixed multiplier", J, J)
report("joint multiplier", K, K)
report("upper on second moment", moment, moment)
report("full upper", price, price)
assert price < Q(".275409")
# Strengthened arithmetic using the same mass and observed rate throughout.
# L_+ <= L/2 + 5(L^2+.35^2)/7. After expanding, mass has a
# positive coefficient and rate a negative one.
gg = Q(".24136") / tmin + Q(".960252856562")
cg = Q("1.058761175118")


def quadratic(m, t):
    second = (
        m - 2 * u + gg + 2 * b * (Q(".295208") + (cg - 1) * t) + b * b * Q("14.475") * t
    )
    return (
        Q(".999132")
        - m
        + r
        + (m - u - b * t) / 2
        + 5 * (second + Q(".35") ** 2 * m) / 7
    )


assert quadratic(1, 0) > quadratic(0, 0) > quadratic(0, 1)
better = quadratic(mass, tmin)
assert better < Q(".275368")
report("joint normalization upper", better, better)
