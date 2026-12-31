"""Small exact check of the headline comparisons, independent of the sieve code."""

from fractions import Fraction as Q
from math import factorial, floor


def require(truth):
    if not truth:
        raise ArithmeticError("bound failed")


def log_unit(x):
    """Enclose log(x) for 1 <= x <= 2 by a positive series and geometric tail."""
    require(1 <= x <= 2)
    y = (x - 1) / (x + 1)
    n = 24
    lower = 2 * sum(y**j / j for j in range(1, 2 * n, 2))
    tail = 2 * y ** (2 * n + 1) / ((2 * n + 1) * (1 - y**2))
    return lower, lower + tail


def cutoff(j, m, index, rounded):
    """Bound log(R log 2 + log(log 2)) without forming M = 2^(2^R)."""
    r = 10000 * j * (11 << m) ** 2
    require(2 ** (index - 1) + 3 <= r < 2**index)
    lo, hi = log_unit(Q(2))
    # -1 < log(log 2) < 0 follows from 1/2 < log 2 < 1.
    require(Q(1, 2) < lo < hi < 1)
    shift = floor(r * lo - 1).bit_length() - 1
    scale = 10**18
    bottom = (r * lo - 1) * scale // 2**shift
    top = r * hi * scale // 2**shift + 1
    left = shift * lo + log_unit(Q(bottom, scale))[0]
    right = shift * hi + log_unit(Q(top, scale))[1]
    require(Q(rounded) - Q("0.005") < left <= right < Q(rounded) + Q("0.005"))
    print(f"m = {m}, first family index {index}, third natural log rounds to {rounded}")
    return index


def exp_lower(x):
    require(x > 0)
    return sum(x**j / factorial(j) for j in range(7))


def main():
    old = cutoff(5669, 5665, 11363, "7875.64")
    new = cutoff(4083, 4079, 8191, "5676.65")
    require(old - new == 3172 and 434 < new <= 8200 < old)
    for packet in [(2, 3, 7, 42), (2, 5, 6, 10, 30)]:
        require(sum(Q(1, x) for x in packet) == 1)
    gamma = Q(29970, 80001)
    require(gamma * exp_lower(Q(".99")) > 1)
    require(exp_lower(Q(1)) > Q("2.718"))
    require(gamma - Q(1000, 2718) > Q(".0065"))
    price = Q("3.273362") + Q("3.511") * Q(".035254") + Q(".00050")
    require(price == Q("3.397638794") < Q("3.398"))
    margin = 1 - Q(".00008") - 3 * Q("3.398") / 11 - Q("2.52606") / 35
    require(margin == Q(19627, 19250000) > Q(".0010195"))
    # k log(k)/(k-1) increases above 1. Here k < 2^217.
    h = 2**217
    require(Q(".0125") * h * 217 * log_unit(Q(2))[1] / (h - 1) < Q("1.89"))
    print("PASS 3172 indices, unit sums, location, price, surplus and small-case limit")


if __name__ == "__main__":
    main()
