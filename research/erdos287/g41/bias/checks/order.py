"""Arity of a sufficient independence hypothesis conditional on the actual eligible labels."""

from fractions import Fraction as F
from math import comb, factorial, prod
from runpy import run_path

module = run_path("/src/g41/bias/checks/quartic.py")
mu, coeff = module["mu"], module["coeff"]
low = F(3187, 1000)
high = F(3194, 1000)
mx = F(21, 10**9)
error = F(1, 10**8)
offset = F(52, 1000)
slope = F(55, 1000)


def three(j):
    # Conditional mean x in [l,h], potential mean s in [l,h+10^-10].
    l = F(j, 1000)
    h = l + F(1, 1000)
    r = h + F(1, 10**10)
    assert 4 * (F(50000000) + error) / (F(50000000) - error) < 4 + F(1, 10**10)
    a, b = l - mx, r
    w9 = ((l - mx) * (l - 2 * mx) - 4 * b + 6) / 42
    w9u = (r * r - 4 * a + 6) / 42
    w2 = 3 + 6 * w9 - b
    w2u = 3 + 6 * w9u - a
    w3 = 1 - w9u - w2u
    w3u = 1 - w9 - w2
    assert min(w2, w3, w9) > 0 and l > 10 * mx
    empty = 1 - r * (w2u / 3 + w3u / 4 + w9u / 10)
    assert empty > 0 and 1 - h * F(667, 3187) > 0
    return empty * (1 - h * F(667, 3187)) - slope * (high - l)


assert __debug__
qmin = min(three(j) for j in range(2700, 3600))
print("three-label lower intercept, units 10^-9 rounded down", qmin * 10**9 // 1)
assert qmin > offset
assert F(666, 1000) / (1 - mx) < F(667, 1000)
for y in (F(-487, 1000), F(406, 1000)):
    assert offset - slope * y - y * y < F(-2, 100)
assert sum(F(4**j, 1) / factorial(j) for j in range(10)) > 50
assert F(667, 3187) * 4 < 1 and F(667, 3187) * 4 / 50 < F(2, 100)
mass = F(100001, 100000)
spread = F(4, 100000) * high**2
lower = (
    F(999131, 1000000)
    - mass
    + offset * F(99999, 100000)
    - slope * high / 100000
    - spread
)
print("three-label example lower, units 10^-9 rounded down", lower * 10**9 // 1)
assert lower > F(5071, 100000)

# Uniform upper envelope conditional on agreement for up to four labels.
prices = F(0)
for (p, s), c in coeff.items():
    k = p + len(s)
    if k:
        z = prod(mu[j] for j in s)
        big = prod(mu[j] + error for j in s)
        prices += (
            abs(c)
            / low ** sum(s)
            * ((big - z) * 7**k + comb(k, 2) * mx * big * 7 ** (k - 1))
        )
print("four-label replacement error, units 10^-9 rounded up", -((-prices) * 10**9 // 1))
assert prices < F(2, 10**6)

rmax = F(42652, 10**6)
rplus = rmax + F(2, 10**6)
assert module["reference"](low) < rmax  # decreasing, checked separately in quartic.py
u = [F(0)]
for j in range(1, 5):
    bounds = []
    for (p, s), c in coeff.items():
        k = p + len(s)
        coeff0 = c * prod(mu[i] for i in s) * comb(k, j)
        bounds.append(sorted([coeff0 * t ** (k - sum(s) - j) for t in (low, high)]))
    u.append(max(abs(sum(x)) for x in zip(*bounds, strict=True)))
    print("order", j, "coefficient absolute upper in 10^-9", -((-u[j]) * 10**9 // 1))
curvature = F(12, 100)
assert 7 - low < 4 and high < 4
assert u[1] < F(43, 1000)
assert u[2] + u[3] * 4 + u[4] * 16 < curvature
y = 7 - high
assert 1 + F(17, 1000) * 7 / low < rplus - u[1] * y + curvature * y * y
assert F(17, 1000) / low < -u[1] + 2 * curvature * y
upper = (
    F(999132, 10**6)
    - F(99999, 100000)
    + mass * rplus
    + u[1] * high / 100000
    + curvature * spread
)
print("four-label conditional upper, units 10^-9 rounded up", -((-upper) * 10**9 // 1))
assert upper < F(41847, 10**6)
assert upper + F(150, 10**6) < F(42, 1000)
