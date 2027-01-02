"""Exact checks for the support and finite-difference regrouping on marked sets.

The algebra is proved for arbitrary sets in Crossing.md. Small assignments
exercise repeated owners, surviving marks, signed scores and the cutoff faces.
"""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def subsets(s):
    for k in range(len(s) + 1):
        yield from combinations(s, k)


def h(x):
    y = 1 / (F("1.4") + x)
    return y * (F(".0394") + y * (F(".1495") + y * F(".5387")))


def nabla(c, r):
    return sum((-1) ** j * comb(r, j) * h(c - r + j) for j in range(r + 1))


def score(a):
    # A signed test function, zero in the presence of a very small mark.
    if not a or min(a) <= 5:
        return F(0)
    return F(sum(x * x for x in a) - 20 * sum(a), 137)


def marks(a):
    return [tuple(x for x, j in a if j == i) for i in range(3)]


def value(a):
    b = marks(a)
    return h(b.count(())) * (sum(map(score, b)) - 1)


def direct(d, s):
    return sum((-1) ** (len(d) - len(e)) * value(s + e) for e in subsets(d))


def grouped(d, s):
    a, b = marks(d), marks(s)
    n = b.count(())
    touched = [i for i in range(len(a)) if a[i]]
    r = len(touched)
    ret = F(0)
    if all(not b[i] for i in touched):
        ret += (-1) ** (len(d) - r) * nabla(n, r) * (sum(map(score, b)) - 1)
    for j in touched:
        if any(b[i] for i in touched if i != j):
            continue
        term = sum(
            (-1) ** (len(a[j]) - len(e)) * score(b[j] + e) for e in subsets(a[j])
        )
        ret += (
            (-1) ** (len(d) - len(a[j]) - r + 1)
            * term
            * nabla(n - int(not b[j]), r - 1)
        )
    return ret


def check(block, limit):
    total = F()
    counts = [0, 0, 0]
    for d in subsets(block):
        size = sum(x for x, i in d)
        if size <= limit:
            s = ()
            counts[0] += 1
        elif size - d[0][0] <= limit:
            s = tuple(e for e in block if e[0] < d[0][0])
            counts[1] += 1
            if s:
                counts[2] += 1
        else:
            continue
        diff = direct(d, s)
        assert diff == grouped(d, s)
        total += diff
    assert total == value(block)
    return counts


limit = F(".474")
largest = F(".500001")
assert 2 * largest > F("1.000001")
assert F(".025") + limit + F(".00001") < F(".4993")
assert F(".025") + limit + largest <= F(".999001")
assert largest < F(23, 42)
assert F(1, 21) < limit and F(19, 42) < limit
print("short and first-crossing exponents", limit, limit + largest)
# High slot gaps, all other sizes below 1.1 with density at most 21 per slot.
eps = F(1, 10**100)
gap = 3 * eps * 11 * 20 * 20 * (F("1.1") * 21) ** 20
assert gap < F(1, 10**65)
assert gap * 10**24 < F(1, 10**41)
print("high-bin sliver volume times 10^65, rounded up", -(-gap * 10**65 // 1))
# One large factor can matter only if the small factors use at least one assigned bin.
# Uniform bound on blended residuals using E N_gap^2 and E (C+lambda)^2.
assert (2 * 15 * F("3.194") + 2 * F("1.00003") * F("3.194") ** 2) < 120
assert 120 * F(1, 10**55) * 10**24 < F(1, 10**27)
k = 11 * 2**4079
assert F(10**24, k) < F(1, 10**1190)
assert F(".00834") + F(1, 10**10) < F(".00835")
counts = [0] * 3
checks = 0
for owners in product(range(3), repeat=5):
    block = tuple(zip((2, 5, 7, 13, 25), owners, strict=True))
    for L in (0, 2, 7, 13, 17, 24, 25, 26, 27, 52):
        counts = [u + v for u, v in zip(counts, check(block, L), strict=True)]
        checks += 1
print("exact marked-set identities", checks)
print("short sets, crossing sets, crossings with untouched smaller marks", *counts)
assert counts[2] > 0
for n in range(25):
    for r in range(n + 1):
        assert nabla(n, r) > 0
    assert sum(comb(n, r) * nabla(n, r) for r in range(n + 1)) == h(0)
print("complete monotonicity and binomial sum identities checked to 24")

# The second owner can have an unselected smaller prime above the pivot.
marked = ((2, 2), (40, 0), (45, 1), (450, 1))
chosen = (marked[1], marked[3])
smaller = tuple(x for x in marked if x[0] < chosen[0][0])
assert sum(x for x, j in chosen) > 474 >= chosen[1][0]
assert marked[2] not in smaller + chosen
assert direct(chosen, smaller) == grouped(chosen, smaller) != 0
print("A crossing can skip another owner's least mark above the pivot.")
