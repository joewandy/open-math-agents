"""Deletion of one prime hit versus deletion of an ordinary label.
All bounds here are finite algebra. The two expectations are unknown.
"""

from fractions import Fraction as F
from math import comb

a, b, d, s = map(F, [".0394", ".1495", ".5387", "1.4"])
tlo, thi = F("3.187"), F("3.194")
lo, hi = F(".9584"), F(".9606")


def h(x):
    z = 1 / (x + s)
    return (a + z * (b + z * d)) * z


def r(c, t):
    return int(c > 0) - c * h(c - 1) + t * h(c)


def coefficients(n, t, target, sign):
    # The cleared numerator has degree at most six. Finite differences
    # give the coefficients in the binomial basis at c=n.
    def at(c):
        return sign * (r(c, t) - target) * (c + s - 1) ** 3 * (c + s) ** 3

    values = [at(n + j) for j in range(8)]
    out = []
    while values:
        out.append(values[0])
        values = [b - a for a, b in zip(values, values[1:])]
    assert out.pop() == 0
    assert all(
        at(n + i) == sum(u * comb(i, k) for k, u in enumerate(out))
        for i in [0, 9, 63, 10**12]
    )
    return out


for n in range(1, 40):
    lowers = coefficients(n, tlo, lo, 1)
    uppers = coefficients(n, thi, hi, -1)
    if min(lowers + uppers) >= 0:
        break
assert min(lowers + uppers) >= 0
print("Nonnegative tail from", n, "in binomial basis")
for name, coef in [("lower", lowers), ("upper", uppers)]:
    print(name, " ".join(map(str, coef)))
for c in range(n):
    assert lo <= r(c, tlo) <= r(c, thi) <= hi
    print(
        "count",
        c,
        "residual times 10^9 outwards",
        r(c, tlo) * 10**9 // 1,
        -(-r(c, thi) * 10**9 // 1),
    )
mlo, mhi = F(".99999"), F("1.00001")
mu_lo, mu_hi = F(".999131"), F(".999132")
neg = F(".016108")
prime = F(1, 3)
# Z is the normalized sum of composite scores; m is not set to one.
az = mu_hi - prime + 2 * neg
assert az < F(".699") and h(0) < F(".301")
# c h(c-1) <= .5: c/(c+.4) <= 1, separate c=1.
assert h(0) < F(".5") and a + b / (2 + s - 1) + d / (2 + s - 1) ** 2 < F(".5")
population = 2**4079
leave = (F(".5") * (mhi + az) + h(0) * az) * thi / (mlo * population)
assert leave < F(1, 10**1200)
norm = thi * (1 / mlo - 1) * h(0) * (mhi + az)
assert norm + leave < F(".000017")
cost_hi = prime + hi * (mu_hi - prime) + (hi - lo) * neg - lo * mlo
cost_lo = prime + lo * (mu_lo - prime) - (hi - lo) * neg - hi * mhi
print("bounds before converting to probability units", cost_lo, cost_hi)
print(
    "offset in 10^-9 rounded outward",
    (cost_lo - norm - leave) * 10**9 // 1,
    -(-(cost_hi + norm + leave) * 10**9 // 1),
)
assert cost_lo - norm - leave > F(".0107")
assert cost_hi + norm + leave < F(".0146")
assert F(".0146") + thi * F(".00857") < F(".042")
assert F(".0107") + tlo * F(".00983") > F(".042")
print("A deletion contrast at most .00857 suffices. Above .00983 the target fails.")
