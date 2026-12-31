"""Small exact checks for Core and Lift. Run with the repository sandbox."""
from fractions import Fraction
from functools import cache, reduce
from itertools import product
from math import gcd, isqrt, lcm, prod
from operator import and_, or_


def threshold(N):
    T = isqrt(N)
    while (T + 1)**1000 <= N**501:
        T += 1
    return T


def bits(sites):
    return sum(1 << i for i in sites)


def submasks(mask):
    part = mask
    while part:
        yield part
        part = (part - 1) & mask
    yield 0


def pairs(omitted):
    return omitted & (omitted >> 1)


def minimal(family):
    out = set()
    for x in sorted(set(family), key=int.bit_count):
        if all(y & x != y for y in out):
            out.add(x)
    return out


def legal(sites, weights, modulus, pins):
    # Enumerate compact local masks before expanding them to interval coordinates.
    states = [(0, 0)]
    for k, w in enumerate(weights):
        states += [(a | (1 << k), (b + w) % modulus) for a, b in states]
    needed = pins & bits(sites)
    choices = set()
    for a, b in states:
        if not b:
            mask = bits(i for k, i in enumerate(sites) if a >> k & 1)
            if mask & needed == needed:
                choices.add(mask)
    return choices


def rows(N, m, T, pins):
    P = lcm(*range(1, T + 1))
    seen = 0
    masks = []
    for p in range(2, N + 1):
        if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            continue
        v = p
        while v <= T:
            v *= p
        sites = list(range(((m + v - 1) // v) * v, N + 1, v))
        if not sites:
            continue
        support = bits(sites)
        assert not seen & support
        seen |= support
        if v == p:
            options = legal(sites, [pow(n // p, -1, p) for n in sites], p, pins)
        else:
            terms = [Fraction(P, n) for n in sites]
            d = lcm(*(x.denominator for x in terms))
            assert d > 1 and p**d.bit_length() % d == 0
            options = legal(sites, [int(d * x) for x in terms], d, pins)
        masks.append((support, options))
    assert seen == bits(n for n in range(m, N + 1) if P % n)
    return seen, masks


def all_subsets():
    count = tests = 0
    for N in range(2, 17):
        D = lcm(*range(1, N + 1))
        sums = [0]
        for n in range(1, N + 1):
            sums += [v + D // n for v in sums]
        for T in sorted({threshold(N), N // 2, N - 1}):
            _, masks = rows(N, 1, T, 0)
            step = D // lcm(*range(1, T + 1))
            for a, total in enumerate(sums):
                local = all(((a << 1) & row) in opts for row, opts in masks)
                assert local == (total % step == 0)
            count += 1
            tests += len(sums)
    print(f"Grid identity passed for {tests} subsets over {count} cap and threshold choices.")


def direct(N, m, T):
    # Global integer oracle. Prune only when no multiple of the remaining
    # weights' common divisor could make the scaled sum integral.
    D = lcm(*range(1, N + 1))
    P = lcm(*range(1, T + 1))
    order = sorted(range(m + 1, N), key=lambda n: n // gcd(P, n), reverse=True)
    steps = [D // P] * (len(order) + 1)
    for k in reversed(range(len(order))):
        steps[k] = gcd(steps[k + 1], D // order[k])

    def visit(k, chosen, total):
        if total % steps[k]:
            return
        if k == len(order):
            yield chosen, total == D
            return
        n = order[k]
        yield from visit(k + 1, chosen, total)
        yield from visit(k + 1, chosen | (1 << n), total + D // n)

    return dict(visit(0, bits([m, N]), D // m + D // N))


def orientations(span, free, masks, frontier):
    # Edges always hit can be discarded. A demand on an impossible edge fails.
    possible = free | sum(reduce(or_, opts) for _, opts in masks)
    fixed = free | sum(reduce(and_, opts) for _, opts in masks)
    edges = pairs(span)
    impossible = edges & ~(possible | (possible >> 1))
    assert all(miss & impossible == impossible for miss in frontier)
    active = edges & ~(fixed | (fixed >> 1)) & ~impossible
    disputed = active & pairs(possible)

    @cache
    def joint(demand):
        return all(any((demand & row) & ~a == 0 for a in opts) for row, opts in masks)

    for required in submasks(active):
        both = required & disputed
        unary = required ^ both
        forced = (unary | (unary << 1)) & possible
        answer = any(joint(forced | left | ((both ^ left) << 1))
                     for left in submasks(both))
        assert answer == any(not (miss & required) for miss in frontier)
    return 1 << active.bit_count()


def pinned():
    cases = [(6, 2), (15, 3), (16, 3), (18, 3), (24, 5), (28, 5),
             (30, 5), (36, 7), (40, 6), (42, 6)]
    total = queries = 0
    print("N m | grid lists | exact lists | minimal misses on grid / at mass one | equal")
    for N, m in cases:
        T = threshold(N)
        pins = bits([m, N])
        span = bits(range(m, N + 1))
        seen, masks = rows(N, m, T, pins)
        free = span ^ seen
        retained = {sum(tup) for tup in product(*(opts for _, opts in masks))}
        oracle = direct(N, m, T)
        assert retained == {a & seen for a in oracle}
        assert all((a | free) in oracle for a in retained)
        projected = {pairs(seen ^ a) for a in retained}
        grid = minimal(pairs(span ^ a) for a in oracle)
        exact = minimal(pairs(span ^ a) for a in oracle if oracle[a])
        assert grid == minimal(projected)
        lift = all(any(e & ~r == 0 for e in exact) for r in projected)
        assert lift == (grid == exact)
        if retained:
            queries += orientations(span, free, masks, grid)
        total += len(oracle)
        print(N, m, "|", len(oracle), "|", sum(oracle.values()), "|",
              len(grid), "/", len(exact), "|", grid == exact)
        if (N, m) == (24, 5):
            assert lift and exact and projected - exact
        if (N, m) == (30, 5):
            i, j = 1 << 13, 1 << 21
            assert all(any(not miss & e for miss in grid) for e in (i, j))
            assert all(miss & (i | j) for miss in grid)
            assert grid != exact and len(grid) == len(exact) == 2
    print(f"Projection passed for {total} grid lists and {queries} reduced edge queries.")
    print("At (30, 5) edges 13 and 21 can each be hit but cannot both be hit.")


def powers():
    assert threshold(160) == 12
    P = lcm(*range(1, 13))
    _, masks = rows(160, 32, 12, bits([32, 160]))
    two = next(opts for row, opts in masks if row & (1 << 32))
    assert bits([32, 80, 160]) in two and bits([32, 160]) not in two
    high = Fraction(P, 32) + Fraction(P, 160)
    low = Fraction(P, 80)
    assert high.denominator == low.denominator == 2 and high + low == 1386
    print("Power row at 160 passed. Splitting layers rejects a legal mask. "
          "Ignoring higher powers accepts an illegal mask.")


def pools(m):
    N, Q, r = 24048, (163, 167, 173), 1301
    T = threshold(N)
    assert T == 156
    assert all(all(q % d for d in range(2, isqrt(q) + 1)) for q in Q + (r,))
    P = lcm(*range(1, T + 1))
    D = P * prod(Q) * r
    span = bits(range(m, N + 1))
    pins = bits([m, N])
    common = bits(n for n in range(m, N + 1) if P % n == 0)
    used = deleted = 0
    sizes = []
    for q in Q:
        sites = list(range(((m + q - 1) // q) * q, N + 1, q))
        safe = [n for n in sites if m < n < N and P % (n - 1) == P % (n + 1) == 0]
        sizes.append(len(safe))
        used |= bits(safe)
        assert not pairs(used)
        common |= bits(sites)
        inv = {n: pow(n // q, -1, q) for n in sites}
        answers = {0: 0}
        for n in safe:
            for a, choice in list(answers.items()):
                answers.setdefault((a + inv[n]) % q, choice | (1 << n))
        assert len(answers) == q
        for a, choice in answers.items():
            weight = sum(D // n for n in safe if choice >> n & 1)
            assert (weight - D // q * a) % (D // P) == 0
        need = sum(inv.values()) % q
        deleted |= answers[need]
        if q == Q[0]:
            bad = next(n for n in sites if m < n < N and P % (n - 1)
                       and all((n - 1) % p for p in Q + (r,)))
            replace = answers[need] ^ answers[(need - inv[bad]) % q] ^ (1 << bad)
    seen = span ^ common
    assert not (used << 1 | used >> 1) & seen
    base = common ^ deleted
    broken = base ^ replace

    def scaled(mask):
        return sum(D // n for n in range(m, N + 1) if mask >> n & 1)

    assert all(D % n == 0 for n in range(m, N + 1) if common >> n & 1)
    assert scaled(base) % (D // P) == scaled(broken) % (D // P) == 0
    sites = list(range(((m + r - 1) // r) * r, N + 1, r))
    assert all(D % n == 0 and seen >> n & 1 for n in sites)
    masks = legal(sites, [pow(n // r, -1, r) for n in sites], r, pins)
    assert len(masks) > 1
    projected, extended = [], []
    for a in masks:
        assert (base | a) & pins == (broken | a) & pins == pins
        assert sum(D // n for n in sites if a >> n & 1) % (D // P) == 0
        want = pairs(seen ^ a)
        got = pairs(span ^ (base | a))
        assert want == got
        assert pairs(span ^ (broken | a)) & ~want & (1 << (bad - 1))
        projected.append(want)
        extended.append(got)
    assert minimal(projected) == minimal(extended)
    print(f"At ({N}, {m}) safe pool sizes {sizes} cover all residues for {Q}.")
    print(f"All {len(masks)} choices on row {r} extend with {len(minimal(extended))} "
          f"minimal miss sets. Unsafe deletion at {bad} creates a new miss.")


if __name__ == "__main__":
    all_subsets()
    powers()
    pinned()
    pools(4727)
    pools(5204)
