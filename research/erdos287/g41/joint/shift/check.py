"""Rational prime-conditioned and complete-anchor bounds for G41."""

import json
from collections import defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from math import comb, factorial
from pathlib import Path
from runpy import run_path

ROOT = Path("/src/g41")
core = run_path(str(ROOT / "pair/switch/verify.py"))
reference = core["m"]
upper, measure, mult, profiles = (
    core[k] for k in ("upper", "mu_upper", "mult", "profiles")
)
SCALE = 10**8
assert reference["unit"] == SCALE
assert reference["price"] < Q("4.130052")
AD = (
    Q(1, 11),
    Q(2, 11),
    Q(1),
    Q(1),
    Q(1),
    Q(-1),
    Q(-1),
    Q(1),
    Q(".86285397"),
    Q("-.95946696"),
    Q(1),
)
NAMES = (
    "I/11 + F",
    "2I/11 + F",
    "I + F",
    "B_F",
    "B_D",
    "-U_D",
    "-U_F",
    "cover",
    "far lower",
    "minus far upper",
    "I + F_all",
)
COEFF = []
for filename, length in [("lower.jsonl", 3), ("joint.jsonl", 5), ("contrast.jsonl", 2)]:
    raw = (ROOT / "joint/shift" / filename).read_bytes()
    print(filename, sha256(raw).hexdigest())
    assert len(raw.splitlines()) == length
    for line in raw.splitlines():
        entries = json.loads(line)
        by_cut = defaultdict(dict)
        for cut, q, c in entries:
            assert cut in (4, 5) and q == sorted(q) and len(q) <= 5
            assert all(type(i) is int and cut <= i <= 25 for i in q)
            assert cut + sum(q) + len(q) <= 30
            assert type(c) is int and 0 < abs(c) <= 2 * SCALE
            assert tuple(q) not in by_cut[cut]
            by_cut[cut][tuple(q)] = c
        assert len(entries) <= 216
        COEFF.append(by_cut)
COEFF.append({4: reference["coeff"]})
COVER = 7
COEFF[COVER][4][()] += 100  # explicit rounding allowance for pointwise domination
PREFIX = {
    q[:i]
    for data in COEFF
    for row in data.values()
    for q in row
    for i in range(1, len(q) + 1)
}


def scores(x):
    seen = {(): 1}
    for i in x:
        for q, v in tuple(seen.items()):
            if q + (i,) in PREFIX:
                seen[q + (i,)] = seen.get(q + (i,), 0) + v
    return [
        sum(
            v * row.get(q, 0)
            for q, v in seen.items()
            for start, row in by_cut.items()
            if x[0] >= start
        )
        for by_cut in COEFF
    ]


def grid():
    total = 0
    loss = [Q() for _ in NAMES]
    peak = [0 for _ in NAMES]
    spare = 10**20
    for r in range(2, 17):
        for j in range(r):
            ordered = 0
            for x in profiles(r, 65 - j):
                ordered += factorial(r) // mult(x)
                total += 1
                estimates = scores(x)
                full = max(estimates[-1], 0)
                f = full if r <= 3 else 0
                assert 0 <= f <= SCALE
                spare = min(spare, estimates[COVER] - f)
                need = [max(b - f, 0) for b in estimates]
                need[-1] = max(estimates[-1] - full, 0)
                need[COVER] = 0
                for k in [5, 6, 9]:
                    need[k] = max(estimates[k] + f, 0)
                if not any(need):
                    continue
                mass = measure(x, j)
                for k, value in enumerate(need):
                    peak[k] = max(peak[k], value)
                    if value:
                        loss[k] += mass * value / SCALE
            assert ordered == (
                comb(65 - j - 4 * r + r - 1, r - 1) if 4 * r + j <= 65 else 0
            )
    assert total == 101287 and loss[-1] == 0 and spare >= 0
    assert max(peak) <= 10**6 * SCALE
    print("profiles", total, "cover spare in 1e-8", spare)
    print("peak correction in 1e-8", peak)
    return loss


def up(q):
    return -(-q * 10**10 // 1)


def down(q):
    return q * 10**10 // 1


def bounds():
    loss = grid()
    lo = []
    for k, (name, admix, by_cut) in enumerate(zip(NAMES, AD, COEFF, strict=True)):
        prime = Q(sum(row.get((), 0) for row in by_cut.values()), SCALE)
        if k == COVER:
            assert prime >= 1
            hi = sum(
                upper({q: Q(v, SCALE) for q, v in row.items()}, start)
                for start, row in by_cut.items()
            )
            print("cover cost upper in 1e-10", up(hi))
            assert hi < Q("4.232")
            lo.append(None)
            continue
        assert prime <= admix
        price = -sum(
            upper({q: Q(-v, SCALE) for q, v in row.items()}, start)
            for start, row in by_cut.items()
        )
        lo.append(price)
        print(
            name,
            "prime",
            prime,
            "preliminary lower, excess upper in 1e-10",
            down(price),
            up(loss[k]),
        )
    print("Paid lower bounds in 1e-10. A negative row corresponds to an upper bound.")
    caps = (Q("4.22"), Q("4.232"), Q("4.232"))
    out = []
    for k, name in enumerate(NAMES):
        if k == COVER:
            out.append(None)
            continue
        row = []
        for a, cap in enumerate(caps):
            mu = Q(1) if a == 0 else Q("2.44073" if lo[k] >= 0 else "2.444032") + a - 1
            row.append(
                mu * lo[k]
                - cap * (loss[k] + Q("1e-8"))
                - (Q("1e-6") if a == 0 else Q("1e-5"))
            )
        out.append(row)
        print(name, *map(down, row))
    return out


def marks(cost, start):
    yield ()
    for i in range(start, cost):
        for rest in marks(cost - i - 1, i):
            yield (i,) + rest


def finite_limit():
    """Feasible weights in the relaxation paying the stated one-root allowances."""
    src = (ROOT / "joint/shift/cap.json").read_bytes()
    print("cap.json", sha256(src).hexdigest())
    mask, tail = json.loads(src)
    bits = int(mask, 16)
    extra = {int(k): v for k, v in tail.items()}
    ticks = 10**15
    totals = defaultdict(int)
    keys = [(a, q) for a in range(4, 31) for q in marks(30 - a, a)]
    assert len(keys) == 515
    ids = defaultdict(list)
    for a, q in keys:
        ids[q].append(a)
    value = 0
    count = 0
    n = 0
    for r in range(2, 17):
        for j in range(1, r):
            slic = sum((-1) ** i * comb(r, i) * (j - i) ** (r - 1) for i in range(j))
            for x in profiles(r, 65 - j):
                use = (bits >> n) & 1
                index = n
                n += 1
                if not use and index not in extra:
                    continue
                assert not (use and index in extra)
                den = factorial(r - 1) * mult(x)
                for i in x:
                    den *= r * i + j
                jensen = Q(65 * r**r * slic, den)
                weight = ticks * Q("4.2") * jensen // 1 if use else extra.pop(index)
                assert 0 < weight <= ticks * Q("4.22") * measure(x, j)
                count += 1
                if r <= 3:
                    value += weight * max(reference["point"](x), 0)
                choices = {(): 1}
                for i in x:
                    for q, v in tuple(choices.items()):
                        if q + (i,) in ids:
                            choices[q + (i,)] = choices.get(q + (i,), 0) + v
                for q, num in choices.items():
                    for start in ids[q]:
                        if x[0] >= start:
                            totals[start, q] += weight * num
    assert n == 79707 and not extra and bits >> n == 0
    phi = Q(value, ticks * SCALE)
    margin = Q(100)
    for a, q in keys:
        low, high, err_up, err_down = core["mark_cost"](q, a)
        val = Q(totals[a, q], ticks)
        assert low - err_down <= val <= high + err_up
        margin = min(margin, val - (low - err_down), high + err_up - val)
    print(
        "finite witness",
        count,
        "profiles",
        len(keys),
        "keys",
        "margin lower and price upper in 1e-10",
        down(margin),
        up(phi),
    )
    assert count == 13199 and bits.bit_count() == 13026 and len(tail) == 173
    assert margin > Q("4.88e-8")
    assert phi < Q("2.74530")


if __name__ == "__main__":
    finite_limit()
    a = bounds()

    assert a[0][0] >= Q(".29025")
    assert a[1][0] >= Q(".57958")
    assert a[2][0] >= Q("2.73956")
    assert a[-1][0] >= Q("3.29814")
    assert a[3][1] >= Q("7.2305") and a[6][1] >= -Q("9.5914")
    assert a[4][2] >= Q("10.8824") and a[5][2] >= -Q("12.8506")
    floor = a[8][1] - AD[8] * Q("4.130052")
    ceil = -a[9][1] + AD[9] * Q("2.73956")
    print("Contrast with prime pairs lower, upper in 1e-10", down(floor), up(ceil))
    assert floor >= Q("3.24040") and ceil <= Q("6.83760")
    assert a[0][1] >= Q(".78308") and a[0][2] >= Q("1.12527")
    assert a[1][1] >= Q("1.55570") and a[1][2] >= Q("2.23342")
    assert a[-1][1] >= Q("8.04988") and a[-1][2] >= Q("11.34803")
    assert a[8][1] >= Q("6.8040346717") and a[9][1] >= -Q("9.4661089187")
    assert Q("2.73956") / (Q("2.444032") * Q("1.00001") ** 2) > Q("1.12")
    print("PASS for the finite certificates and the conditional price implications")
