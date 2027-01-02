"""Check the residual comparison budgets and an exact repair of a finite coupling."""

from fractions import Fraction as F
from itertools import permutations, product
from math import factorial

tlo, thi = F("3.187"), F("3.194")
mlo, mhi = F(".99999"), F("1.00001")
# Account for both signs and a change of the rate in each good cell.
assert F(".999132") - mlo + F(".015") * mhi + F(".000021") + F(".00215") < F(".017")
switch = F(".999131") - mhi + F(".04428") * mlo - F(".000055")
assert switch > F(".0433")
print(
    "conservative switched lower bound, before exponentially small changes",
    float(switch),
)
# Pair domination by twice the product suffices for the real selection argument.
second = F(".1581") / tlo + 2 * F(".699") ** 2 * F("1.00003")
assert second < F("1.03")
assert thi + 2 * F("1.00003") * thi**2 < 24
assert 2 * 24 + 2 * F("1.00003") * thi**2 < 120
assert second - 2 * (F(".999131") - F(1, 3)) + mhi < F("3.05")
bound = (F(".0433") - F(".0146")) / thi - F(".000216") - F(1, 10**10)
print("lower bound on the stopped sum, units of 10^-9 rounded down", bound * 10**9 // 1)
assert bound > F(".00876")
assert (F(".017") - F(".0107")) / tlo + F(".000216") + F(1, 10**10) < F(".0022")
# Exponents in units of a. Good normalizers and exceptional rows.
assert F(".18") - F(".115") > F(".064")
assert F(".114") / 2 - F(".001") > F(".055")
assert F(".064") - F(".001") > F(".055")
assert F(".055") - F(".002") > F(".05")
assert 2 * F(".474") + F(".025") < 1
assert F(".18") - F(".115") - F(".001") > F(".06")


# A direct finite transport exercise. On a forbidden edge (i,j), a donor
# (s,t) must have both cross edges allowed. Forbidden row and column masses
# together are < 1, so one exists. Each swap only decreases forbidden mass.
def repair(plan, bad):
    plan = [row[:] for row in plan]
    n = len(plan)
    prob = sum(map(sum, plan))
    assert prob == 1
    totals = lambda a: ([sum(x) for x in a], [sum(x) for x in zip(*a, strict=True)])
    rows, cols = totals(plan)

    def collision():
        return sum(plan[i][j] for i, j in bad)

    cost = collision()
    for i, j in bad:
        assert (
            sum(rows[s] for s in range(n) if (s, j) in bad)
            + sum(cols[t] for t in range(n) if (i, t) in bad)
            < 1
        )
        for s, t in list(product(range(n), repeat=2)):
            if not plan[i][j]:
                break
            if (i, t) in bad or (s, j) in bad:
                continue
            w = min(plan[i][j], plan[s][t])
            plan[i][j] -= w
            plan[s][t] -= w
            plan[i][t] += w
            plan[s][j] += w
    assert collision() == 0
    assert totals(plan) == (rows, cols)
    assert min(map(min, plan)) >= 0
    return plan, cost


def check():
    n = 6
    bad = {(i, i) for i in range(n)} | {(i, (i + 1) % n) for i in range(n)}
    worst = F(0)
    for number, x in enumerate(permutations(range(n)), 1):
        plan = [[F(1 + 6 * (j == x[i]), 2 * n * n) for j in range(n)] for i in range(n)]
        result, cost = repair(plan, bad)
        change = (
            sum(
                abs(a - b)
                for xs, ys in zip(plan, result, strict=True)
                for a, b in zip(xs, ys, strict=True)
            )
            / 2
        )
        assert change <= 2 * cost
        worst = max(worst, change / cost)
    print(
        "couplings checked with no lost marginal",
        number,
        "max total variation / bad mass",
        worst,
    )


check()

# Both repaired models have sufficient total occupancy. The O/H ratio is
# bounded below by t / E(C^2). The second moment is in group-average units.
repair_error = F(1, 10**100)
exceptional_error = F(1, 10**10)
assert thi + 2 * F("1.00003") * thi**2 + exceptional_error + repair_error < 24
assert F(".13279") * 24 < tlo
assert (exceptional_error + repair_error) / tlo < F(1, 10**9)
ratio = 1 + 2 * F("1.00003") * thi + F(1, 10**9)
assert F(".1353") * ratio < 1
print("Repaired comparison laws only, occupancy / hits exceeds 0.1353.")


# The new aggregate proxy moments and the two priced pivot bounds
# also hold in both comparison laws. All errors beyond 1e-12 below
# have the exponential allowances in Compatible.
eps = F(1, 10**12)
cy = F(".96753")
shift = F(".00081")
assert (cy**2 + shift**2) * F("1.00003") + eps < F(".960252856562")
assert (cy + shift) * F("1.00003") + eps < F("1.058761175118")
assert tlo / mhi > F("3.18")
small = F(167, 10**9) * thi**2 / (F("3.18") - 2) ** 2 + eps
assert small < F(".0000013")
assert F("7.86") - F(".755") - F(".00001") > 7
assert 7 * (2 - 5 * F(".000000021")) > F("13.99")
assert F("7.8") * (2 - F(".000000021")) > F("15.59")


def exp_lower(x):
    return sum(x**i / factorial(i) for i in range(40))


assert exp_lower(F("13.99")) > 10**6
assert exp_lower(F("15.59")) > 5 * 10**6
early = small + F(".0000012") * mhi + eps
assert early < F(".000003")
sn = F("11.8")
sn_rare = F(".00001068")
tail = F(".000035")
# N_4 is the count of genuine rough labels here, allowing negligible repeats.
n_early = small * (2 * sn) + F(".0000012") * sn * thi + eps
n_rare = tail + 2 * F("1.00003") * thi**2 * sn * sn_rare + eps
assert n_early < F(".00008") and n_rare < F(".00262")
bad = early + tail + eps
upper = bad + F(".000214") + F(".12") * (n_early + n_rare) / tlo + eps
assert upper < F(".00036")
assert bad < F(".00004")
assert F(".0433") - F(".999132") + mlo - early - upper > F(".04379")
assert F("1.03") * bad < F(".0065") ** 2
assert F(".017") - F(".999131") + mhi + F(".0065") < F(".025")
print("Two to eight factors in the comparison laws, below .025 and above .04379.")
