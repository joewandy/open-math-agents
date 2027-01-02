"""Directed certificate for the change in the integer resampling model.
No shifted-prime distribution statement is verified by this calculation.
"""

from fractions import Fraction as F
from math import comb, factorial, lcm

s = F(754551547, 10**9)
q = F(226871053, 10**9)
mu = F(999131759, 10**9)
v = F(31168455, 10**9)
a = F(85, 1000)
offset = F(444, 10000)
low = [0, 0, F(1, 8), F(1, 2), F(3, 4)]
degree = 72


def poly(t):
    p = [F(0)] * (degree + 6)

    def add(weight, j, r):
        # Negative r means to ignore the signal count entirely at the reference law.
        if r < 0:
            decay = F(1)
            x, y = t, mu - F(1, 3)
        else:
            decay = s + r
            x, y = t - j * q / s, mu - q + (r - 1) * v - F(r, 3)
        assert 5 * decay < 14
        assert abs(x) + 5 * abs(y) < 20
        c = weight * s**j / factorial(j)
        for k in range(degree + 1):
            p[k + j] += x * c
            p[k + j + 1] -= y * c
            c *= -decay / (k + 1)

    add(F(1), 0, -1)
    for j, r in enumerate(low):
        add(F(1, 2 - r), j, r)
        add(F(1 - r, 2 - r), j, 2)
        add(F(-1), j, 1)
    p[0] -= t * (offset + a * t)
    p[1] += t * a
    assert 5 * s < 4
    assert sum(F(4**j, factorial(j)) for j in range(5)) < 60
    error = 11 * 20 * 60 * F(14 ** (degree + 1), factorial(degree + 1))
    assert error < F(1, 10**12)
    p[0] -= error
    return p


def certify(p):
    # Convert powers of lambda to Bernstein coefficients for lambda=5z.
    n = len(p) - 1
    power = [p[k] * 5**k / comb(n, k) for k in range(n + 1)]
    common = lcm(*(a.denominator for a in power))
    nums = [int(v * common) for v in power]
    bb = [sum(comb(i, k) * nums[k] for k in range(i + 1)) for i in range(n + 1)]

    def prove(x, den, depth):
        assert depth <= 10
        if min(x) > 0:
            return 1, depth, F(min(x), den)
        left = []
        right = []
        while x:
            left.append(x[0] << (len(x) - 1))
            right.append(x[-1] << (len(x) - 1))
            x = [u + v for u, v in zip(x, x[1:])]
        n1, d1, l = prove(left, den << n, depth + 1)
        n2, d2, r = prove(right[::-1], den << n, depth + 1)
        return n1 + n2, max(d1, d2), min(l, r)

    return prove(bb, common, 0)


assert __debug__
for t in (F(3187, 1000), F(3194, 1000)):
    subdiv, depth, x = certify(poly(t))
    print(
        "t",
        t,
        "intervals",
        subdiv,
        "max depth",
        depth,
        "slack times 10^9 rounded down",
        x * 10**9 // 1,
    )

# Total variation bound for a single term, including the full reference term.
eps = F(1, 10**7)
hitmax = F(21, 10**9)
# Signal plus prime mass is bounded by 3 times the conditional hit probability.
tv = 5 * 9 * hitmax + 2 * 5 * eps + 3 * hitmax
assert tv < F(21, 10**7)
# The absolute conditional score means divided by p_i sum to at most 2,
# and perturbing the two coefficients costs at most 5 eps altogether.
entry = tv * (1 + F(10, 3)) + F(25, 3) * eps
# Each of five corrections involves a convex combination and one subtraction.
assert 11 * entry < F(12, 100000)
# Above lambda=5 use the independent law and exp(-5) < .01, |score|/p_i< 1.
assert sum(F(5**j, factorial(j)) for j in range(8)) > 100
assert -F(2, 100) > offset + a * (F(3194, 1000) - 5)
print("statistical error times 10^9 rounded up", -((-11 * entry) * 10**9 // 1))
print("affine lower bound", offset - F(12, 100000), "+", a, "times t minus lambda")
# Compare a sufficient reference bound to the actual target.
assert sum(F(3187, 1000) ** j / factorial(j) for j in range(12)) > F(1000, 42)
assert F(42, 1000) * (1 - F(6657, 10000)) < F(15, 1000)
assert F(42, 1000) * (1 - F(6657, 10000) + F(6657, 30000)) < F(3, 100)
assert F(3, 100) ** 2 / 4 < F(15, 1000)
print("Reference quadratic upper comparison passed.")
