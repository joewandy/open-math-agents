"""Consequences of the calibrated 150-mark comparison. Synthetic measures only."""

from fractions import Fraction as Q

# Narrow T to one permissible value for this comparison.
T = Q("35.083426")
# Complete-cycle term and interval allowance from checks/coupled.txt.
# The model/calibrate.py bound includes the baseline displacement.
price = Q("3.625637796248") + Q(".325387223689") / 4 + Q(11, 3) * Q(".042422055552")
upper = 1 + price * T / 11
lower = 1 + (1 - Q(1, 2**4079)) * T / 3
assert upper < Q("13.32") and lower > Q("12.694")
assert 3 / T < Q(".086")
assert Q("3.187") / 24 > Q(".13279")
print(
    "J/H lower and (J+off)/H upper in 1e-9", lower * 10**9 // 1, -(-upper * 10**9 // 1)
)
for name, a, b, sq, x, y in [
    ("23", Q("2.44073"), Q("2.444032"), Q("1.89512"), Q(".63"), Q("9.79")),
    ("all", Q("2.66619"), Q("2.671807"), Q("2.001151"), Q(".71"), Q("10.77")),
]:
    joint = (upper - lower) / a
    cost = 2 * x * ((1 - x / 2) * lower + y - upper) + 2 * y * a - 11 * y * y / T
    ratio = (cost - sq) * 11 / (T * b * b)
    assert joint < Q(".26") and ratio > Q("1.14")
    print(
        name,
        "mean upper, cross ratio lower in 1e-9",
        -(-joint * 10**9 // 1),
        ratio * 10**9 // 1,
    )
deficit = ((26 - upper) * T - 300) / Q("126.5")
assert deficit > Q("1.14")
print("deficit lower in 1e-9", deficit * 10**9 // 1)
print("PASS for the comparison only")
