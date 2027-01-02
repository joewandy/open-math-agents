"""Arithmetic for the test on untouched partners, including the weighted Cauchy cost."""

from fractions import Fraction as Q

t = Q("3.187")
u = Q("3.194")
m = Q("1.00001")
p = Q("0.000000021")
small = Q(2, 10**8)
l = Q("0.0476")
second = Q(269153787102, 10**12) - Q(1, 9) + Q(1, 10**8)
assert second < Q(".1581")
assert l < Q(1, 21) and Q(".025") + 2 * l < Q(".121")
assert Q("1.00001") * Q(".1581") / l + Q(1, 10**8) < Q("3.33")
square = Q(".1581") / t + Q("3.33") / (1 - small) ** 2
assert square < Q("3.38")
zdev = square - 2 * (Q(".999131") - Q(1, 3)) + m
assert zdev < Q("3.05")
print(
    "E Z^2 and E (Z-1)^2, micro-units rounded up",
    *(-(-x * 10**6 // 1) for x in (square, zdev)),
)
counts = (
    p / t
    + (1 + Q(1, 10**7)) * (1 + Q(1, 10**12)) ** 2 / (1 - small) ** 2
    - 1 / (1 + small)
)
assert counts < Q(167, 10**9)
assert Q(".301") ** 2 * Q("3.05") * Q(167, 10**9) < Q(".000215") ** 2
price = Q(".301") ** 2 * counts * zdev
print("normalized variance of mask, times 10^12 rounded up", -(-counts * 10**12 // 1))
print("Cauchy price squared, times 10^12 rounded up", -(-price * 10**12 // 1))
assert price < Q(".000215") ** 2
error = Q(".5") * (m + Q(".699")) + Q(".301") * Q(".699")
assert p / t * error + error / (2**4079 * Q(".99999")) < Q(1, 10**8)
assert Q(".000215") + Q(1, 10**8) < Q(".000216")
assert Q(".000216") + Q(".00835") < Q(".00857")
print("Real deletion against eligibility costs below .000216")
