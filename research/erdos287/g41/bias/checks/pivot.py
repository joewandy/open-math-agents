"""Exact rational and integer checks for the last-composite reduction in Pivot.md.

The sieve arrays are supersolutions, verified for both recursions. The
number of iterations used to find them is irrelevant to the certificate.
"""

from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, isqrt
from runpy import run_path

H = 20
N = 100
SCALE = 10**44
EPS = 10**12


def up(x, y):
    return -(-x // y)


@cache
def table(b, H=H, iterations=75):
    weights = [b * (i + 1) ** b * (EPS + 1) for i in range(N * H)]
    denoms = [i**b for i in range(N * H)]
    tail = up(3 * b * (H * (N + 1)) ** b * SCALE * 2, N * 2**N)

    def step(data, negative):
        cost = tail
        result = [SCALE if negative else 0] * (N * H)
        for i in range(N * H - 1, (2 if negative else 1) * H - 1, -1):
            cost += up(weights[i] * data[i - H], EPS * i)
            value = up(cost, denoms[i])
            if negative and value >= SCALE:
                break
            result[i] = value
        return result

    # At v >= N use 2**(-floor(v)). Both children satisfy the bound at the join.
    assert Q(1, 2) * (1 + Q(1, N + 1)) ** b < Q(3, 5)
    assert (1 + Q(1, EPS)) * 6 * b * Q(N + 1, N) ** b / N < 1
    minus = [SCALE] * (N * H)
    for _ in range(iterations):
        minus = step(step(minus, False), True)
    plus = step(minus, False)
    assert all(a <= b1 for a, b1 in zip(step(plus, True), minus))
    for data in (minus, plus):
        assert max(data[-H:]) * 2 ** (N - 1) <= SCALE
    for a in (minus, plus):
        assert all(u >= v for u, v in zip(a[H:], a[H + 1 :]))
    return plus, minus


def sieve_bound(b, d, h):
    # h is the least allowed log size in units of 1/84.
    i = (H * d * 84) // h
    assert H <= i < N * H
    return Q(max(v[i] for v in table(b)), SCALE)


def cover_relerr(b, d, h, total, ratio):
    a = sieve_bound(b, d, h)
    # Small row comparisons, endpoint errors and replacing K-b by K.
    z = Q(11, 10**9)
    err = (1 + a) * (1 + z) / (1 - z if ratio else 1) - 1
    assert err < total
    print(
        "support",
        d,
        "min",
        h,
        "roots",
        b,
        "relative sieve error in 1e-12 units, up",
        up(a.numerator * 10**12, a.denominator),
    )


if __name__ == "__main__":
    tiny = Q(1, 10**10)

    lo = (
        Q(".01249")
        * (1 - tiny)
        * (2828 - Q("20.001")) ** 2
        / ((1 + tiny) * (2828 - 19))
    )
    hi = Q(".01249") * (2831 - Q("18.999")) ** 2 / ((1 - tiny) * (2831 - 19))
    assert lo * Q(".99999") / 11 > Q("3.187") and hi * Q("1.00001") / 11 < Q("3.194")
    assert lo > 35 and hi < Q("35.122")
    # The ordinary survival count.
    xl, xu = Q("37.5"), Q("37.7")
    assert lo * Q("11.79064") / 11 > xl and hi * Q("11.79066") / 11 < xu
    assert Q(".025") + 4 * 8197 * Q(1, 10**8) + Q(".972") < Q(".998")
    assert Q(".025") + 2 * 8197 * Q(1, 10**8) + Q(".473") < Q(".499")
    assert Q(".0125") - Q(".0124901") - 8 * Q(1, 10**14) > Q(".000009")
    eps = Q(2, 10**7)
    for b in range(1, 5):
        cover_relerr(b, Q(".972"), 4, eps, False)
    # P(0)=1 and every consecutive-root pair is nonnegative at all integers.
    coeff = [Q(1), -Q(7, 69), Q(13, 3312), -Q(5, 72864), Q(1, 2185920)]
    for n in range(5):
        assert sum(c * comb(n, j) * factorial(j) for j, c in enumerate(coeff)) == Q(
            (n - 32) * (n - 33) * (n - 45) * (n - 46), 2185920
        )
    w = [v + eps * abs(v) for v in coeff]
    p = [sum(w[i] * comb(i, j) * xl ** (i - j) for i in range(j, 5)) for j in range(5)]
    early = sum(max(v, 0) * (xu - xl) ** j for j, v in enumerate(p))
    assert early < Q(".00134498")
    print("early in 1e-12 units, up", up(early.numerator * 10**12, early.denominator))

    # Long pivot profiles at three lower cuts. Use the same independently bounded
    # convolution as marginal.py, with a single slot type above each threshold.
    mod = run_path("/src/g41/bias/checks/marginal.py")
    mesh = mod["MESH"]
    scale = mod["PRECISION"]
    assert mesh == 84
    cuts = (4, 5, 6)
    masses = (Q(".003086"), Q(".000381"), Q(".000035"))
    for deg in (24, 32):
        density, bounds = mod["density_engine"](deg, lambda h: h, lambda h: mesh)
        for h, limit in zip(cuts, masses, strict=True):
            low = high = Q()
            for length in range(9, mesh // h + 1):
                a, e = density((h,) * length, mesh - 1)
                low += max(0, Q(mesh * (sum(a) - e), scale * factorial(length)))
                high += Q(mesh * (sum(a) + e), scale * factorial(length))
            assert low > Q(".00000101")
            assert Q("3.194") * (high + Q(1, 10**8)) < limit
            print(
                "long labels, degree",
                deg,
                "cut",
                h,
                "upper in 1e-12 prime units",
                up(high.numerator * 10**12, high.denominator),
            )
        density.cache_clear()
        bounds.cache_clear()
    # Conditional survival count among the other labels.
    d = Q(".473")
    for h, eps1, eps2, allow in (
        (4, Q(".0000001"), Q(".000125"), None),
        (5, Q(".000002"), Q(".0128"), Q(".0465")),
        (6, Q(".000035"), Q(".1155"), Q(".157")),
    ):
        cover_relerr(1, d, h, eps1, True)
        cover_relerr(2, d, h, eps2, True)
        if h == 4:
            assert xu * (1 + eps1) < Q("37.71")
            assert xu * (1 + eps1) + xu**2 * (eps2 + 2 * eps1) < 39
        else:
            assert (1 + eps1) * h / (4 * xl) + eps2 + 2 * eps1 < allow

    # The loss for capping the per-label negative price at 0.12.
    assert Q(213736341, 10**12) + Q(1, 10**8) < Q(".000214")
    long = Q(".000214")
    for prob, mass in zip((Q(".0465"), Q(".157"), Q(1)), masses, strict=True):
        if prob < 1:
            root = Q(1 + isqrt(39 * prob * 10**16 // 1), 10**8)
            assert root**2 >= 39 * prob
            cost = Q("38.7") * prob + root
        else:
            cost = Q("38.71")
        long += mass * (prob + Q(".12") * cost / Q("3.187"))
    assert long < Q(".000992")
    print(
        "long bound including cap cost in 1e-12 units, up",
        up(long.numerator * 10**12, long.denominator),
    )
    assert Q(".999132") - Q(".99999") + Q(".001345") + Q(".001") + Q(".0405") == Q(
        ".041987"
    )
    print("The remaining 2 through 8 factor estimate is an open input.")
