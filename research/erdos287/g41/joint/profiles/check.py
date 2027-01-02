"""Rational enclosures for a signed rough-divisor test under confinement.

All discrete integral estimates are directed. Distribution inputs are paper
assumptions, not checked by this script.
"""

from fractions import Fraction as Q
from math import isqrt

R = Q(".474")
eta = Q(1, 10**8)
delta = 40 * eta
err = Q(1, 10**6)
a_lo = 1 / (R + Q(41, 10**8))
a_hi = 1 / R
U = 10**18


def ceil(t):
    return -(-t // 1)


def show(name, lo, hi):
    assert lo <= hi
    print(name, "in 1e-9", lo * 10**9 // 1, ceil(hi * 10**9))


def root_up(q):
    return Q(1 + isqrt(q * U**2 // 1), U)


def log_bound(v):
    # For 1 <= v <= 2, log(v) = 2 atanh((v-1)/(v+1)).
    # Scale down larger arguments. Integer truncation is per term.
    assert v >= 1
    k = 0
    while v > 2:
        k += 1
        v /= 2
    y = (v - 1) / (v + 1)
    a, b = y.numerator, y.denominator
    x, z = a, b
    total = 0
    for j in range(1, 42, 2):
        total += 2 * U * x // (j * z)
        x *= a * a
        z *= b * b
    return Q(total + k * log2_lo, U), Q(total + 22 + k * log2_hi, U)


log2_lo = log2_hi = 0
assert 2 * Q(1, 3) ** 43 / (43 * (1 - Q(1, 9))) < Q(1, U)
lo, hi = log_bound(Q(2))
log2_lo, log2_hi = int(lo * U), int(hi * U)


def triples(n=4096):
    # In increasing order a <= b <= c, integrate first over a.
    # The inner antiderivatives are given in README.md.
    low = [Q(), Q()]
    high = [Q(), Q()]
    for st, en in [(Q(1, 3), R), (R, Q("0.5")), (Q("0.5"), 1 - R)]:
        step = (en - st) / n
        for i in range(n):
            c = st + i * step
            d = c + step
            if en <= R:
                l = log_bound(c / (1 - 2 * c))[0]
                u = log_bound(d / (1 - 2 * d))[1]
                for j in (1, 2):
                    low[j - 1] += (
                        step * ((1 - 2 * R) / R) ** j * Q(l / (d * (1 - d)) * U // 1, U)
                    )
                    high[j - 1] += (
                        step
                        * ((1 - 2 * R) / R) ** j
                        * Q(ceil(u / (c * (1 - c)) * U), U)
                    )
                continue
            # For c >= R split at h = 1-R-c. h^j log(R/h)
            # is increasing on [0,1-2R]. On either side of 1/2
            # w = min(c,1-c) is monotone.
            a, b = 1 - R - d, 1 - R - c
            g, h = sorted((min(c, 1 - c), min(d, 1 - d)))
            l, u = log_bound(g / R)[0], log_bound(h / R)[1]
            x, y = log_bound(R / a)[0] if a else Q(), log_bound(R / b)[1]
            for j in (1, 2):
                ll = l if j == 1 else (1 - d) * l - (h - R)
                uu = u if j == 1 else (1 - c) * u - (g - R)
                ll = (max(0, ll) + a**j * x / (1 - c)) / (d * R**j)
                uu = (uu + b**j * y / (1 - d)) / (c * R**j)
                low[j - 1] += step * Q(ll * U // 1, U)
                high[j - 1] += step * Q(ceil(uu * U), U)
    return list(zip(low, high, strict=True))


def small():
    l, u = log_bound(1 / (1 - R))
    a, b = log_bound((1 - R) / R)
    two = [(l / R + a, u / R + b), ((l - R) / R**2 + a, (u - R) / R**2 + b)]
    three = triples()
    # The piecewise linear limiting scores are in [0,1]. Bound the
    # pointwise error by the number of proper nonempty subsets times err.
    # The absolute mass on r sorted factors is at most
    # log(1/eta)^(r-1)/(r-1)! by inserting the total log size.
    assert log_bound(1 / eta)[1] < 19
    out = []
    for r, rows, mass in [(2, two, 19), (3, three, 181)]:
        jolt = (2**r - 2) * err
        pad = 50 * eta + Q(1, 10**8)
        vals = []
        for j, (l, u) in enumerate(rows, 1):
            error = pad + mass * ((1 + jolt) ** j - 1)
            vals.append((l - error, u + error))
            show(f"r={r}, moment {j}", *vals[-1])
        out.append(vals)
    return out


def moments():
    assert Q(".025") + 8197 * eta + R + Q(".00001") < Q(".4993")
    assert Q(".025") + 2 * 8197 * eta + 2 * R + Q(1, 10**12) < Q(".974")
    assert Q(27, 10) ** 28 > 10**12
    assert (R + delta + Q(1, 10**100)) * (1 + Q(1, 10**100)) / (
        1 - Q(1, 10**12)
    ) < 1 / a_lo
    assert Q(41, 10**8) / R + Q(1, 10**90) < err
    assert (a_hi**2 + 1) * Q(2, 10**8) < err
    mu_lo, mu_hi = a_lo - 1 - 2 * err, a_hi - 1 + 2 * err
    low, high = mu_lo / (1 + err), mu_hi / (1 - err)
    off_l, off_h = a_lo**2 - 2 * a_lo - 4 * err, a_hi**2 - 2 * a_hi + 4 * err
    show("a", a_lo, a_hi)
    show("mean and square per d", mu_lo, mu_hi)
    show("mean and square per hit", low, high)
    show("distinct-pair increment", off_l, off_h)
    assert Q("1.10969") < low <= high < Q("1.10972")
    assert Q(".23143") < off_l <= off_h < Q(".23145")
    two, three = small()
    pos = two[0][0] + three[0][0]
    sq_l, sq_h = two[1][0] + three[1][0], two[1][1] + three[1][1]
    missing = high - sq_l
    neg = pos - high
    upper = (root_up(56200000 * missing) + two[0][1] + three[0][1] - low) / 2 + Q(
        ".002"
    )
    show("r=2,3 share of composite energy", sq_l / high, sq_h / low)
    show("r>=4 mean per hit", low - two[0][1] - three[0][1], high - pos)
    show("r>=4 square per hit", low - sq_h, missing)
    print(
        "negative mass per hit lower 1e-9, upper integer", neg * 10**9 // 1, ceil(upper)
    )
    print("absolute mass per hit lower 1e-9", (pos + neg) * 10**9 // 1)
    floor = (pos + neg) ** 2 * (1 - err) ** 2 * (1 - Q(11, 10**100)) / Q("1.00001")
    print("positive comparison floor in T units 1e-9", floor * 10**9 // 1)
    assert neg > Q(".43875") and (pos + neg) > Q("1.9872") and upper < 1875
    assert floor > Q("3.948") and Q("4.22") * neg > Q("1.84")
    assert sq_l / high > Q(".7747") and sq_h / low < Q(".7789")
    assert low - two[0][1] - three[0][1] > -Q(".442")
    assert low - sq_h > Q(".245") and missing < Q(".250")
    return mu_lo, mu_hi, off_l, off_h


def floor(name, value):
    print(name, "lower in 1e-9", value * 10**9 // 1)


def budgets(mu_min, mu_max, off_min, off_max):
    # Within-group, near and far composite budgets under confinement.
    t0, t1 = Q("35.0834257"), Q("35.0834264")
    y0, y1 = 11 / t1, 11 / t0
    w0, w1 = Q(".99999"), Q("1.00001")
    z0, z1 = y0 * w0, y1 * w1
    rate = Q("11.851648")
    total = 3 * rate * z0
    xl = (rate - 1) * z0
    xu = Q("4.130053")
    jmax = xu + z1
    e = jmax - total / 3
    x1 = 2 * total / 9 - root_up(total * 2 * e / 3) / 3 - 2 * e / 3
    x2 = total / 4 - jmax / 2
    near = (total - jmax) / 2
    assert xl > Q("3.40237") and e > 0
    floor("total prime second moment", total)
    floor("prime adjacent, step 1", x1)
    floor("prime step 2", x2)
    floor("prime sum of steps 1 and 2", near)
    show("same group composite", xl + off_min, xu + off_max)
    show("same group relative", (xl + off_min) / mu_max**2, (xu + off_max) / mu_min**2)
    assert xl + off_min > Q("3.6338") and xu + off_max < Q("4.36151")
    assert (xl + off_min) / mu_max**2 > Q("2.9508")
    assert x1 > Q("1.2169") and x2 > Q(".5651") and near > Q("3.3520")
    # Rational cyclic filter, offsets 0, 1, 2 and 3 through 5.
    b, c, f = Q(".40"), Q(".18"), Q("-.36")
    assert 1 + 2 * b + 2 * c + 6 * f == 0
    s = 1 + 2 * b + 2 * c - 6 * f
    n = 1 + 2 * b * b + 2 * c * c + 6 * f * f
    m = (1 + c - 2 * b * b) / (3 + c - 4 * b)
    assert m == Q(43, 79)
    assert 4 * (c - f) * (1 - 2 * c + f) > (b - f) ** 2
    gap = total * m - z1
    full = (gap - 2 * err * s) ** 2 / (mu_max * n)
    single = (xl - 4 * err) ** 2 / mu_max
    floor("composite weighted contrast", gap - 4 * err * s)
    floor("all-offset profile dispersion", full)
    floor("same to far profile dispersion", single)
    assert full > Q("13.79") and single > Q("10.43")
    assert gap - 4 * err * s > Q("5.7541")
    # The profile imbalance is forced against labels with >=4 factors.
    # The single-prime partner bound is the 4.22 square.
    tiny = Q("4.22") * (2 * 19 + 6 * 181) * err + 2 * err
    charge = a_hi + tiny
    floor("negative mixed contribution for r>=4", xl - charge)
    assert xl - charge > Q("1.2878")
    # Normalize B=(T/11)1. Use the positive square in README.md.
    theta, g, b = Q(".344"), Q(".28"), Q("-.096")
    upper_mean = -Q(".438") * w0
    vmax, vmin = Q(".250") * w1, Q(".245") * w0
    base = (2 * theta - theta**2) * xl - 2 * theta * charge - theta**2 * z1
    base += 2 * b * (upper_mean + theta * w1) - b * b * w1 - y1 * vmax
    correction = 2 * g * (y0 * vmin + theta * z0 - Q(".0002")) - g * g * (
        a_hi * y1 + Q(".00001")
    )
    for name, val in [("affine only", base), ("projected", base + correction)]:
        floor("tail pair " + name, val)
        floor("tail relative " + name, val / (Q(".442") * w1) ** 2)
    assert base > Q(".3768") and base + correction > Q(".4282")
    assert base + correction > Q("2.192") * (Q(".442") * w1) ** 2
    print("PASS arithmetic under the stated distribution assumptions")


if __name__ == "__main__":
    budgets(*moments())
