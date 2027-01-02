"""Rational enclosure for Switch's four-factor term below the edge."""

from fractions import Fraction as F
from itertools import chain

S, L, W, Z = map(F, [".012", ".474", ".450", ".462"])
A = 1 - 2 * Z
MESH = 10**28
N = 32


def log_unit(v):
    assert 1 <= v <= 2
    t = (v - 1) / (v + 1)
    return 2 * sum(t**j / j for j in range(1, 63, 2))


def log_lower(v):
    assert 1 <= v < 64
    power = 0
    while v >= 2:
        v /= 2
        power += 1
    a = log_unit(v) + power * log_unit(F(2))
    return F((MESH * a) // 1, MESH)


def log_series(u, a, b):
    # log(u) + log(1 + a*y/b)
    return [log_lower(u)] + [-((-a / b) ** j) / j for j in range(1, N + 1)]


def inv_series(b, a):
    # 1 / (b + a*y)
    return [(-a / b) ** j / b for j in range(N + 1)]


def cells(a, b):
    c, h = (a + b) / 2, (b - a) / 2
    e = c - (S if b <= L else Z)
    f = 1 - c - Z
    if min(e, f) >= 8 * h:
        yield c, h, e, f
    else:
        yield from cells(a, c)
        yield from cells(c, b)


def quadrature(c, h, e, f):
    assert c >= A and c <= F(1, 2) and h <= F(".2")
    assert 8 * h <= min(e, f, c, 1 - c)
    first = c < L
    if first:
        assert c + h <= L
    else:
        assert c - h >= L
    lo = log_series(e / S if first else Z / e, h, e)
    if not first:
        lo[1:] = [-v for v in lo[1:]]
    hi = log_series(Z / f, -h, f)
    hi[1:] = [-v for v in hi[1:]]
    assert max(lo[0], hi[0]) <= 4
    p = [3 * L - 2 * S - 1 - 3 * max(0, L - c), 3 * h if first else 0]
    assert abs(p[0]) + 4 * abs(p[1]) <= 4
    for q in (inv_series(c, h), inv_series(1 - c, -h), lo, hi):
        p = [sum(x * q[j - i] for i, x in enumerate(p[: j + 1])) for j in range(N + 1)]
    val = h / (3 * W) * sum(2 * p[j] / (j + 1) for j in range(0, N + 1, 2))
    return F((MESH * val) // 1, MESH)


def show(label, lo, hi, places=14):
    def digits(z):
        return f"{z // 10**places}.{z % 10**places:0{places}d}"

    print(label, digits((lo * 10**places) // 1), digits(-((-hi * 10**places) // 1)))


def main():
    assert L == S + Z and W == Z - S and A > 2 * S
    assert 2 * 6 * (F(1, 3) ** 63) / (63 * (1 - F(1, 9))) < F(1, MESH)
    grid = list(chain(cells(A, L), cells(L, F(1, 2))))
    assert len(grid) < 1000
    assert sum(2 * h for c, h, *_ in grid) == F(1, 2) - A
    norm = 4 * 2 / A * 4 * 5**2 / (3 * W)
    assert norm < 10**4
    tol = F(10000, 4 ** (N + 1)) + F(10**6, MESH)
    assert tol < F(2, 10**16)
    m = sum(quadrature(*args) for args in grid)
    print("cells", len(grid), "degree", N)
    show("simplex", m - tol, m + tol)
    lo = F(".316746149391")
    hi = F(".316746149393")
    assert lo < m - tol - F(1, 10**20) and m + tol + F(1, 10**20) < hi

    # The signed term uses the identical unweighted mass in both transfers.
    tlo, thi = F(35), F("35.122")
    rlo, rhi = F(".99999"), F("1.00001")
    blo, bhi = F(".999999"), F("1.000001")
    e = F(1, 10**9)
    upper = thi / (11 * rlo) * ((F("4.22") - rlo * blo) * hi + e * (1 + blo))
    floor = -thi / (11 * rlo) * bhi * (rhi * hi + e)
    cap_low = (
        tlo
        / (11 * rhi)
        * (1 - F(1, 10**100))
        * ((F("4.22") - rhi * bhi) * lo - e * (1 + bhi))
    )
    assert floor > F("-1.011363") and upper < F("3.256564")
    assert cap_low > F("3.24516")
    show("B4 lower bound magnitude", -floor, -floor)
    show("B4 upper bound", upper, upper)
    show("cost floor for this majorant only", cap_low, cap_low)

    # Expense of the other lengths if one takes this full B4 allowance.
    for label, target in [
        ("projection", F("2.38")),
        ("separation", F("2.25")),
        ("payment", F("2.21")),
    ]:
        rem = target - F("3.256564")
        print(label, "remaining allowance times 10^6", int(rem * 10**6))


if __name__ == "__main__":
    main()
