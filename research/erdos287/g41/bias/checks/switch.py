"""Integer checks for Switch.md. This does not verify the character or transfer lemmas."""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement
from math import comb, factorial, prod
from pathlib import Path


def parts(n, low=1):
    if not n:
        yield ()
    for j in range(low, n + 1):
        for p in parts(n - j, j):
            yield (j,) + p


def log_bound(x, lower, upper=None):
    """Compare rational positive arguments by Taylor bounds for exp in [0,2]."""
    for u, below in ((Q(lower), True), (Q(upper or "4"), False)):
        if u == 4:
            continue
        assert 0 <= u <= 2
        total = sum(u**k / factorial(k) for k in range(20))
        if below:
            assert total + 2 * u**20 / factorial(20) < x
        else:
            assert x < total


def floor_micro(q):
    return q * 10**6 // 1


raw = list(
    map(
        int,
        Path("/src/g41/credit/checks/dual.txt").read_text().splitlines()[1].split()[2:],
    )
)
qs = [p for n in range(11) for p in parts(n)]
assert len(qs) == 139
co = {p: y - x for p, x, y in zip(qs, raw[:139], raw[139:278])}
normal = 3 * co[()]
assert normal == 948727907511
assert [qs.index((j,)) for j in range(1, 11)] == [1, 3, 6, 11, 18, 29, 44, 66, 96, 138]
assert [qs.index((j, 9 - j)) for j in range(1, 5)] == [88, 92, 94, 95]
assert [qs.index((j, 10 - j)) for j in range(1, 6)] == [126, 133, 135, 136, 137]
beta = lambda *p: Q(co.get(p, 0), normal)
bounds = list(
    map(Q, ".33137 .297 .260 .176 .116 .043 .0042 .00097 .00789 .000985".split())
)
for j, u in enumerate(bounds, 1):
    assert 0 <= -beta(j) <= u and beta() + beta(j) >= 0
assert (beta() + beta(1) + 2 * beta(10)) * normal == 2
pair_bounds = {
    9: list(map(Q, ".00064 .00260 .00543 .03783".split())),
    10: list(map(Q, ".00904 .00097 .00156 .00231 .00201".split())),
}
for degree, values in pair_bounds.items():
    for i, v in enumerate(values, 1):
        assert 0 < beta(i, degree - i) <= v
assert 20 * 20 * 11 * 2 * 21**20 * 2 * Q("1e-100") * 10**12 < Q("1e-50")
print("Singleton and pair coefficients and filled high gaps pass")

L = Q(".474")


def lo(i):
    return Q(max(2, 2 * i - 1), 42) if i else 0


def hi(i):
    return Q(2 * i + 1, 42) if i else Q(1, 21)


def G(indices):
    if 0 in indices:
        return Q(0)
    c = Counter(indices)
    value = sum(
        a * prod(comb(c[j], m) for j, m in Counter(p).items()) for p, a in co.items()
    )
    return max(0, Q(value, normal))


def lowmarks(left=19, j=1):
    yield ()
    for i in range(j, 11):
        c = max(2, 2 * i - 1)
        if c <= left:
            for t in lowmarks(left - c, i):
                yield (i,) + t


@cache
def b(t):
    y = 0
    for mask in range(1 << len(t)):
        a = tuple(v for i, v in enumerate(t) if mask & (1 << i))
        y += (-1) ** (len(t) - len(a)) * gg(a)
    return y


gg = cache(G)
u = list(lowmarks())
Lmax = max(u, key=lambda t: abs(b(t)))
Rmax = max(u, key=gg)
assert len(u) == 168 and abs(b(Lmax)) < Q(".632784")
print(
    "Selected mark count and maximum coefficient micro-units",
    len(u),
    floor_micro(abs(b(Lmax))) + 1,
)


def possible(total, minimum=1):
    return (
        sum(x for x, y in total) <= 1 + Q(1, 10**100)
        and sum(y for x, y in total) >= minimum
    )


# Split each bin by L. Ignore the tiny gaps, separately charged in the paper.
# In the triple shell x+y>L, this enumerates a superset of possible cases.
counts = Counter()
for i, j, k in combinations_with_replacement(range(22), 3):
    for short in (1, 2, 3):
        rng = [
            (lo(v), min(hi(v), L)) if h < short else (max(lo(v), L), hi(v))
            for h, v in enumerate((i, j, k))
        ]
        if any(a >= b for a, b in rng) or not possible(rng):
            continue
        if rng[0][1] + rng[1][1] <= L:
            continue
        if rng[2][0] >= 1 - L + Q(1, 10**100):
            continue
        D = G(()) + sum(G((u,)) - G(()) for u in (i, j, k)[:short])
        delta = G((i, j, k)) - D
        counts[short] += 1
        if short == 3:
            assert i and i + j >= 11 and delta == 0, (i, j, k, delta)
        elif short == 1:
            assert i <= 1 and -2 * bounds[-1] <= delta <= 0, (i, j, k, delta)
        elif i:
            assert i + j >= 9
            assert -bounds[-1] <= delta <= beta(i, j), (i, j, k, delta)
        else:
            assert j in (9, 10) and delta == -beta(j), (i, j, k, delta)
print("Upper and lower triple shell bounds pass", dict(counts))

assert Q(".000985") * (Q(".500001") - L) / (L * Q(".5")) < Q(".00011")
pos = Q(0)
for degree, vlist in pair_bounds.items():
    value = Q(0)
    for i, v in enumerate(vlist, 1):
        j = degree - i
        if (i, j) == (1, 9):
            continue
        value += (
            v * (hi(i) + hi(j) - L) ** 2 / (2 * lo(i) * lo(j) * (1 - hi(i) - hi(j)))
        )
    assert value < (Q(".000008") if degree == 9 else Q(".00048"))
    pos += value
log_bound(Q(3, 2), ".405")
d19 = (
    Q(".00904")
    * (hi(1) - lo(1) + (hi(9) - L) * Q(".405"))
    / (lo(9) * (1 - hi(1) - hi(9)))
)
assert d19 < Q(".00071")
h0 = L - hi(9)
b0 = Q(1, 21)
log_bound(b0 / h0, ".78", ".80")
bad = Q(".00789") * (b0 - h0 - h0 * Q(".78")) / ((L - b0) * L) + Q(".000985") * h0 * Q(
    "1.80"
) / (hi(9) * L)
assert bad < Q(".00055")
pos += d19 + bad
log_bound(Q(".264") * 21, "0", "1.72")
log_bound(Q(".052001") * 21, "0", ".09")
neg = Q(".00011") + Q(".000985") * Q(".052001") * Q("1.81") / ((L / 2) * L)
assert pos + Q(1, 10**50) < Q(".00171") and neg + Q(1, 10**50) < Q(".000936")
print(
    "Micro-units for low-factor upper bounds",
    floor_micro(pos) + 1,
    floor_micro(neg) + 1,
)
assert (Q("1.00397933") + Q(".01639621") + Q("1e-8")) * Q("1.00001") < Q("1.0205")
e = Q("1e-5")
t = Q("35.122") / (11 * (1 - e))
small = t * (Q("4.22") * Q(".00171001") + Q("1.000001") * Q("1.0001") * Q(".00093601"))
assert small < Q(".0261")
alpha = 1 + 3 * (t * Q("1.000001") * Q("1.0205") + Q(".026101"))
gamma = 1 + t * Q("1.000001") * Q("2.491") + Q(".000001")
assert alpha < Q("10.855") and gamma < Q("8.954")
assert (Q("10.855") + 3 * Q(".25")) * Q(".086") < 1
assert (Q("8.954") + Q("2.67")) * Q(".086") < 1
assert Q("8.954") + Q("2.69") < Q("11.648")
for bound, cut in [
    (Q("10.855") + 3 * Q(".26"), 35 * (1 - e) / (3 * (1 + e))),
    (Q("10.855") + 3 * Q(".30"), Q("11.82")),
    (Q("8.954") + Q("2.86"), Q("11.82")),
]:
    assert bound < cut
assert ((1 - 8 * e) * 35 + Q(".474") - 3 * e) / (3 * (1 + e)) > Q("11.82")
print(
    "Micro-units for small, intercept A, intercept B",
    *[floor_micro(q) + 1 for q in (small, alpha, gamma)],
)

tail = Q(2 * 36**106, factorial(106)) / (1 - Q(36, 107))
assert tail < Q(".00002444")
tail_price = t * Q("5.221") * Q(".0000245")
assert tail_price < Q(".00041")
assert Q("1.0001") * (Q(".00171001") + Q(".0000245")) / (1 - e) < Q(".00175")
assert Q("10.855") + 3 * (Q(".26") + Q(".00041")) < Q("11.648")
assert Q("10.855") + 3 * (Q(".32") + Q(".00041")) < Q("11.82")
large = t * (Q("3.221") * Q(".04468") + Q("1.0002") * Q(".00524"))
assert large < Q(".477")
assert gamma + large + tail_price + Q("2.21") < Q("11.648")
assert gamma + large + tail_price + Q("2.38") < Q("11.82")
print(
    "Micro-units for absolute tail and large four-factor upper bounds",
    floor_micro(tail_price) + 1,
    floor_micro(large) + 1,
)
