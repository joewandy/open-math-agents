"""Exact quartic certificate, ordered expansion and reference budget.
No measurement or bound on the multilinear sums on shifted integers is assumed here.
"""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, factorial, prod

raw = [
    30827,
    -7370568,
    101601978,
    -161736396,
    68876029,
    1586680,
    158583642,
    -469037829,
    290630933,
    23802204,
    -142154824,
    200493196,
    87131994,
    -235638958,
    92964107,
]
coefs = [F(a, 10**9) for a in raw]
keys = [(i, j) for j in range(5) for i in range(5 - j)]
b = F(665720, 10**6)
lift = F(1, 10**6)


def coeffs(c):
    x = F(c - 3, 3)
    p = [sum(k * x**i for (i, j), k in zip(keys, coefs) if j == r) for r in range(5)]
    if c == 0:
        p[0] -= 1 - b
        p[1] += 1
    p[0] += lift * (1 + x**4)
    return p


def hull(C, d):
    t = F(3, C - 3)
    p = [F(0)] * 5
    for (i, j), k in zip(keys, coefs):
        r = 4 - i - j
        p[j] += k * t**r * comb(d, r) / comb(4, r)
    p[0] += lift * (1 + (d == 4) * t**4)
    return p


def gram(p):
    e, d, c, b, a = p

    def test(h):
        u = c - 2 * h - b * b / (4 * a)
        w = e - h * h / a
        v = d - b * h / a
        return u, w, 4 * u * w - v * v

    assert a > 0
    # h fixes the constant coefficient in the first square after multiplying by a.
    # det = 8/a h^3 - 4*c/a h^2 + (2*d*b/a-8*e)*h +const.
    # smaller critical point:
    D = c * c - 3 * d * b + 12 * e * a
    if D < 0:
        return None
    from math import isqrt

    scale = 10**14
    z = (c - F(isqrt(int(D * scale**2)), scale)) / 6
    h = F(round(z * scale), scale)
    return h if min(test(h)) >= 0 else None


@cache
def stir(i, p):
    return (
        int(p == 0)
        if not i
        else (0 if not p else stir(i - 1, p - 1) + p * stir(i - 1, p))
    )


def parts(n, m=1):
    if not n:
        yield ()
    for i in range(m, n + 1):
        for s in parts(n - i, i):
            yield (i,) + s


coeff = Counter()
ac = dict(zip(keys, coefs))
for ij in [(0, 0), (4, 0)]:
    ac[ij] += lift
for (i, j), a in ac.items():
    for z in range(j + 1):
        for h in range(i + 1):
            d = a * comb(j, z) * (-b) ** (j - z) * comb(i, h) * (-1) ** (i - h) / 3**h
            for p in range(h + 1):
                for s in parts(z):
                    coeff[p, s] += (
                        d
                        * stir(h, p)
                        * factorial(z)
                        / prod(map(factorial, (*s, *Counter(s).values())))
                    )
mu = [0] + [
    F(x, 10**12) for x in (665720323663, 157712331742, 44204731808, 13596425319)
]


def certificate():
    for c in range(10):
        h = gram(coeffs(c))
        assert h is not None
        print("hit count", c, "square parameter", h)
    for d in range(5):
        h = gram(hull(10, d))
        assert h is not None
        print("tail coefficient", d, "square parameter", h)
    print("The quartic majorizes the clipped empty-group contribution.")


lo = F(3187, 1000)
hi = F(3194, 1000)


def basis_at(t, p, s):
    return t ** (p + len(s) - sum(s)) * prod(mu[j] for j in s)


def reference(t):
    return sum(a * basis_at(t, p, s) for (p, s), a in coeff.items())


def budget():
    margin = F(1, 10**10)
    lower = (
        F(1249, 100000)
        * (1 - margin)
        / (1 + margin)
        * (2828 - F(20001, 1000)) ** 2
        / (2828 - 19)
    )
    upper = F(1249, 100000) * (2831 - F(18999, 1000)) ** 2 / (1 - margin) / (2831 - 19)
    assert lower * F(99999, 100000) / 11 > lo
    assert upper * F(100001, 100000) / 11 < hi
    scale = 10**12
    print("Rate endpoints", lo, hi)
    terms = Counter()
    byn = Counter()
    stars = Counter()
    print(
        "Number of prime slots, composite powers, exact coefficient before t^(-sum powers), reference at left in units 10^-12 rounded down"
    )
    for (p, s), a in sorted(
        coeff.items(), key=lambda item: (item[0][0] + len(item[0][1]), item[0])
    ):
        if not a:
            continue
        n = p + len(s)
        b0 = basis_at(F(1), p, s)
        terms[n - sum(s)] += a * b0
        byn[n] += a * basis_at(lo, p, s)
        if n >= 2:
            stars[n] += 1
        print(p, s, a, a * basis_at(lo, p, s) * scale // 1)
    assert stars == {2: 8, 3: 7, 4: 5}
    for n in range(5):
        print(
            "size",
            n,
            "left contribution in units 10^-12 rounded down",
            byn[n] * scale // 1,
        )

    def poly(c, z):
        x = F(c - 3, 3)
        return sum(a * x**i * (z - b) ** j for (i, j), a in ac.items())

    def difference(p, s):
        result = F()
        for u in range(p + 1):
            for subset in product((0, 1), repeat=len(s)):
                result += (
                    (-1) ** (p - u + len(s) - sum(subset))
                    * comb(p, u)
                    * poly(u, sum(a * z for a, z in zip(subset, s, strict=True)))
                )
        return result

    for n in range(5):
        for p in range(n + 1):
            for vs in product((F(-1), F(0), F(1, 3), F(1)), repeat=n - p):
                from itertools import permutations

                rhs = F()
                for (r, s), a in coeff.items():
                    if r == p and len(s) == len(vs):
                        rhs += (
                            a
                            * factorial(p)
                            * sum(
                                prod(v**e for v, e in zip(vs, perm, strict=True))
                                for perm in permutations(s)
                            )
                        )
                assert rhs == difference(p, vs)

    deriv = sum(
        max(h * a * lo ** (h - 1), h * a * hi ** (h - 1)) for h, a in terms.items()
    )
    print("upper derivative, units 10^-12 rounded up", -((-deriv) * scale // 1))
    assert deriv < 0
    base = reference(lo) - 1
    print("reference less one, units 10^-12 rounded up", -((-base) * scale // 1))
    assert base < F(-957348, 10**6)
    assert coeff[0, ()] > 1
    single = (coeff[0, ()] - 1) * F(1, 100000) + sum(
        abs(coeff[0, (j,)]) * F(1, 10**8) * lo ** (1 - j) for j in range(1, 5)
    )
    assert single < F(4, 10**7)
    print("marginal error, units 10^-12 rounded up", -((-single) * scale // 1))
    goal = base + single + F(999132, 10**6) + F(205, 10**6)
    print("conditional upper bound, units 10^-12 rounded up", -((-goal) * scale // 1))
    assert goal < F(42, 1000)
    print(
        "The signed discrepancy across 20 kinds of tuples must still be bounded on the actual progression."
    )


if __name__ == "__main__":
    assert __debug__
    certificate()
    budget()
