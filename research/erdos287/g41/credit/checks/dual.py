"""Independent checks of two dual certificates, plus the singleton diagnostic."""

from collections import Counter
from fractions import Fraction as F
from math import prod, factorial, comb
from pathlib import Path


def parts(size, lo=1):
    if not size:
        yield ()
    for j in range(lo, size + 1):
        for t in parts(size - j, j):
            yield (j,) + t


def weight(s):
    return F(21, prod(j**v * factorial(v) for j, v in Counter(s).items()))


def cost(profile, prices):
    freq = Counter(profile)
    return sum(v * prod(comb(freq[j], t) for j, t in mark) for mark, v in prices)


def check(line):
    _, level, *a = line.split()
    a = list(map(int, a))
    ps = list(parts(21))
    lo = [q for j in range(10) for q in parts(j)]
    lo += [q for q in parts(10) if int(level) == 3 or len(q) <= 2]
    hi = [q for j in range(10, 21) for q in parts(j) if len(q) <= 2 and q not in lo]
    hi += [q for q in ps if len(q) in (2, 3) or len(q) >= 4 and min(q) >= 2]
    l = len(lo)
    assert len(a) == 2 * l + len(hi) and ps[-1] == (21,)
    on, off, extra = a[:l], a[l : 2 * l], a[2 * l :]
    left = sum((v - u) * weight(q) for u, v, q in zip(on, off, lo))
    right = sum(v * weight(q) for v, q in zip(off + extra, lo + hi))
    # The weighted sum of all on/off masses except prime is exactly 20.
    eps = 0
    for y in (on, off):
        prices = [
            (tuple(Counter(q).items()), v) for q, v in zip(lo + hi, y + extra) if v
        ]
        eps = max(eps, max(cost(p, prices) for p in ps[:-1]))
        assert cost((21,), prices) == y[0]
    assert left > 0
    bound = (right - on[0] - 20 * eps) / left
    print(
        "size-10 tests",
        l - 97,
        "column error units",
        eps,
        "exact p >=",
        bound,
        "floor",
        int(bound * 10**7),
        "/ 10000000",
    )
    # The price of assuming only unconditional marginals, without independent labels.
    terms = [
        (tuple(Counter(q).items()), v - u) for u, v, q in zip(on, off, lo) if v != u
    ]
    second = sum(weight(s) * F(cost(s, terms), left) ** 2 for s in ps)
    assert sum(weight(s) * F(cost(s, terms), left) for s in ps) == 1
    score = F(off[0] - on[0], left)
    neg = sum(weight(s) * max(0, -F(cost(s, terms), left)) for s in ps)
    print(
        "score squared",
        int(10**7 * second),
        "prime",
        int(10**7 * score),
        "negative",
        int(10**7 * neg),
        "floored in units of 1/10000000",
    )
    assert score - neg >= bound
    if int(level) == 3:
        assert score - neg > F(3007471, 10**7)
        assert 11 * (score - neg - F(26, 1000)) > F(43, 500) * F(35122, 1000) * F(
            100001, 100000
        )
    assert bound > F(3, 11)
    if int(level) == 3:
        assert bound > F(3, 10)
        # p(1-exp(-T/(11p))) increases with p. exp(10)>1+10+50+1000/6>200.
        assert F(35, 1) / (11 * F(3, 10)) > 10
        assert 11 * F(3, 10) * F(199, 200) > F(43, 500) * F(35122, 1000)


for line in Path(__file__).with_name("dual.txt").read_text().splitlines():
    check(line)
# In the 3/11 example, conditional on a marked hit, all the other labels
# in that group have hit probability d/p independently.
L = 2**4079
assert F(35, 3) * (1 - F(1, L)) > 11
assert sum(F(11**r, factorial(r)) for r in range(14)) > 20000
assert F(1, 20000) < F(101, 5200)
print("model singleton fraction < 1/20000, sufficient threshold 101/5200")
