"""Exact circulant calculation for the G41b confinement test."""

from fractions import Fraction as Q
from itertools import product


def kernel(x, y, z):
    row = [1, 0, 0, -x, -y, -z, -z, -y, -x, 0, 0]
    a = sum(row)
    assert min(x, y, z) >= 0 and a > 0
    A = [[Q(row[(j - i) % 11]) for j in range(11)] for i in range(11)]
    M = [r + [Q(i == 0)] for i, r in enumerate(A)]
    for j in range(11):
        assert M[j][j] > 0
        M[j] = [x / M[j][j] for x in M[j]]
        for i in range(11):
            if i != j:
                M[i] = [v - u * M[i][j] for v, u in zip(M[i], M[j])]
    B = [r[-1] for r in M]
    assert all(sum(x * y for x, y in zip(r, B)) == (i == 0) for i, r in enumerate(A))
    assert min(B) >= 0
    return a, B


def test(x, y, z, h, s, d, b):
    a, B = kernel(x, y, z)
    H = Q("35.0834257") * Q(".99999")
    T = Q("35.0834264")
    p = 2 / h - B[0]
    diag = p - B[2]
    margin = p * diag - 2 * B[1] ** 2
    err = Q(".00001")
    gain = 2 * (
        (s + d) * Q("1.5760")
        - s * (1 - a) * err
        + h * ((s + d * B[0]) * Q(".8860") - d * (1 / a - B[0]) * err)
        - b * (s * a + d) * err
    ) - (
        (s * s + 2 * s * d + d * d * B[0]) * Q("2.2406")
        + (s * s * (1 - a) + d * d * (1 / a - B[0])) * err
    )
    per = (
        2 * h * (b - Q("14.17254"))
        + 2 * b * a * Q("2.44073")
        - 11 * b * b * a * Q("1.00001") / H
        + gain / Q("1.00001")
        - Q("1.89512")
    )
    bound = per * 11 * H / T**2
    pure = (bound - a * Q("9.345704")) / (1 - a)
    assert min(diag, margin, gain, per) > 0
    print("inverse first three", *B[:3])
    print("principal minor margins", diag, margin)
    print("gain per T, net per H", gain, per)
    print("weighted, pure in T units", bound, pure)
    return bound, pure


Hmin = Q("35.0834257") * Q(".99999")
mmax = Q("1.00001")
assert Q("2.444032") * mmax < Q("2.44406")
bound, pure = test(*map(Q, (".28", "0", ".14", ".8813", ".703", ".348", "25.3")))
assert bound > Q("2.5113") and pure > Q("1.2096")
assert Q("2.5113") > Q(".4204") * Q("2.44406") ** 2
assert Q("1.2096") > Q(".2024") * Q("2.44406") ** 2
cost = 507 - (26 - Q("14.17254")) * Hmin / mmax
assert cost < Q("92.06049")


def min_loss(c_min, total_min):
    # Each c>13 can be projected down to 13 without increasing the cost,
    # preserving the direction of each of these two bad events.
    return min(
        sum((13 - c) ** 2 for c in z)
        for z in product(range(14), repeat=3)
        if min(z) < c_min or sum(z) < total_min
    )


for c, k, f, price in [
    (4, 23, "8.5", ".004"),
    (3, 21, "10.5", ".154"),
    (2, 19, "12.5", ".25"),
    (1, 18, "16", ".36"),
]:
    cap = Q(f)
    threshold = min(min_loss(c, k), (13 - cap / 4) * cap)
    lower = 1 - cost / threshold
    print(
        "all counts, total, score below, cost threshold, fraction floor (ppm)",
        c,
        k,
        f,
        threshold,
        lower * 10**6 // 1,
    )
    assert lower > Q(price)
print("PASS")

# Secondary parameters for a slightly stronger plain difference
weighted2, plain2 = test(
    *map(Q, (".286", "0", ".143", ".8054", ".703", ".318", "25.8"))
)
assert weighted2 > Q("2.3757") and plain2 > Q("1.2221")
assert Q("1.2221") > Q(".2045") * Q("2.44406") ** 2
print("PASS second test")
