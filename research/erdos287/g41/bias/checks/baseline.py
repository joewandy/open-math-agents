"""Constants for two observed deletion laws and their common baseline."""

from fractions import Fraction as F

small = F(1, 10**12)
e = F(2, 10**8)
q = F(2, 10**7)
rel = F(3, 10**7)
K = 2**4079
tlo, thi = F("3.187"), F("3.194")
p = F(21, 10**9)
# Prime anchor and r other masks. Omitting the reserved root is critical.
assert F(".025") + 2 * 8197 * F(1, 10**8) < F(".026")
assert F(101, 100) * F(".01249") * F(1, 10**14) / (2809 * F(".000009") ** 2) < F(
    1, 10**9
)
assert (1 - q) * (1 - small) * (1 - F(1, K)) / (1 + e) ** 2 > 1 - rel
assert (1 + q) * (1 + small) / (1 - e) ** 2 < 1 + rel
second = (1 + q) * (1 + small) ** 2 / (1 - e) ** 3 + p * (1 + rel) / tlo
assert second < 1 + rel
var = 3 * rel * thi**2
mean = rel * thi
print("upper relative second moment times 10^10", -(-second * 10**10 // 1))
print(
    "absolute mean error and centered second moment times 10^12",
    -(-mean * 10**12 // 1),
    -(-var * 10**12 // 1),
)

# g(lambda)=(w lambda/t - 1) H(lambda)
h = F(".301")
w = F(".66579843")
slope = h * (w / tlo + 1 - w)
quad = h * (w / tlo + (1 - w) / 2)
smooth = slope * mean + quad * var
assert smooth < F(".0000013")
print("one-law expectation vs g(t), 10^-12 rounded up", -(-smooth * 10**12 // 1))

# Conditional original integer marginal with the product rule at the other labels.
# The exact weight is w_j = W_j[f]-1/3, close to w.
err = F(2, 10**8)
assert abs(F(999131759155, 10**12) - F(1, 3) - w) + F(1, 10**8) + F(1, 10**12) < err
assert w + err < 1
e1 = thi + mean
e2 = (1 + rel) * thi**2
# H_ber - H_pois via sum p_j^2; H without slot j vs H_ber via p_j.
poisson = h * p * (e1 + e2 / tlo)
drop = h * p * e1 / tlo
mean_shift = h * err * e1 / tlo
total = poisson + drop + mean_shift
print(
    "one-law cost of product approximation, 10^-12 rounded up", -(-total * 10**12 // 1)
)
print("baseline difference, 10^-12 rounded up", -(-2 * (total + smooth) * 10**12 // 1))
assert 2 * (total + smooth) < F(".000003")
assert F(".008567") + F(".000003") <= F(".00857")
