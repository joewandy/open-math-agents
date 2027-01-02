"""Check the finite decomposition of the fourth Laplace kernel at the diagonal.

For each of four vertices choose a nonincident edge to cancel. A repeated edge
leaves its endpoint sum as a numerator. Expand each such sum, thereby deleting
one slack variable per duplicate edge. The elementary area cases are proved in
../Upper.md.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product

V = tuple(range(4))
E = tuple(combinations(V, 2))
choices = [tuple(e for e in E if i not in e) for i in V]
counts = Counter()
areas = Counter()
seen = 0
for selected in product(*choices):
    seen += 1
    mult = Counter(selected)
    dup = [e for e, c in mult.items() if c == 2]
    assert max(mult.values()) <= 2
    rem = [e for e in E if not mult[e]]
    deg = Counter(v for e in rem for v in e)
    for equal in product(*dup):
        if not dup:
            assert len(rem) == 2 and len(deg) in (3, 4)
            key, area = (
                ("two disjoint", F(1)) if len(deg) == 4 else ("two touching", F(1, 2))
            )
        elif len(dup) == 1:
            assert len(rem) == 3
            (v,) = equal
            if deg[v] == 1:
                (neighbor,) = [w for e in rem if v in e for w in e if w != v]
                assert deg[neighbor] >= 2
                key, area = "one equality at leaf", F(0)
            else:
                assert deg[v] == 2 and sorted(deg.values()) == [1, 1, 2, 2]
                key, area = "one equality internal", F(1, 2)
        else:
            assert len(dup) == 2 and len(rem) == 4 and set(deg.values()) == {2}
            assert tuple(sorted(equal)) in rem
            key, area = "two equalities on cycle", F(1, 2)
        counts[key] += 1
        areas[key] += area
assert seen == 81
for key, n in sorted(counts.items()):
    print(key, n, areas[key])
volume = sum(areas.values()) / (2**4 * 3)
assert volume == F(3, 4)
print("Unit diagonal volume", volume)
