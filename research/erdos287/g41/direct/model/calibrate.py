"""Two rational certificates on the G41 continuous 65-bin profile masses."""

import json
from collections import Counter
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from itertools import chain
from math import comb, factorial, prod
from pathlib import Path
from runpy import run_path

ROOT = Path("/src/g41")
PAYLOAD = (ROOT / "direct/checks/marks.json").read_bytes()
assert (
    sha256(PAYLOAD).hexdigest()
    == "5df40567d1bff4e8032c256e1d8f339344395256f0498f27918897548f299ebb"
)
N, Z, *_, COEFS = json.loads(PAYLOAD, parse_float=F)
MARKS = [tuple(map(int, key.split(","))) if key else () for key in COEFS]
INDEX = {q: j for j, q in enumerate(MARKS)}
LIMIT = max(chain(*MARKS)) + 1
assert (N, Z, LIMIT, INDEX[()], len(INDEX), len(MARKS)) == (65, 4, 17, 0, 150, 150)
PREFIX = {q[:p] for q in MARKS for p in range(1, len(q) + 1)}
UNIT = 10**25
RATE = 10**9
GRID = 640


def multiplicity(xs):
    return prod(map(factorial, Counter(xs).values()))


def profiles(r, total, first=Z):
    if r == 1:
        if total >= first:
            yield (total,)
        return
    for i in range(first, total // r + 1):
        for tail in profiles(r - 1, total - i, i):
            yield (i,) + tail


def costs(x):
    # Expand binomial multiplicities, preserving repeated entries.
    d = {(): 1}
    for i in x:
        for q, v in tuple(d.items()):
            z = q + (i,)
            if z in PREFIX:
                d[z] = d.get(z, 0) + v
    return {INDEX[q]: v for q, v in d.items() if q in INDEX}


def enclosures():
    lo, hi = Counter(), Counter()
    count = 0
    for r in range(2, N // Z + 1):
        fac = factorial(r - 1)
        for j in range(1, r):
            vol = sum((-1) ** i * comb(r, i) * (j - i) ** (r - 1) for i in range(j))
            assert 0 < vol <= fac
            ordered = 0
            for x in profiles(r, N - j):
                count += 1
                m = multiplicity(x)
                ordered += factorial(r) // m
                key = tuple(i for i in x if i < LIMIT)
                a = UNIT * N * vol
                b = fac * m
                low = a * r**r // (b * prod(i * r + j for i in x))
                poly = [1]
                for i in x:
                    poly.append(0)
                    for k in range(len(poly) - 1, 0, -1):
                        poly[k] = (i + 1) * poly[k] + i * poly[k - 1]
                    poly[0] *= i + 1
                high = -(
                    -a * poly[j] // (b * comb(r, j) * prod(i * (i + 1) for i in x))
                )
                assert 0 <= low <= high
                lo[key] += low
                hi[key] += high
            expected = comb(N - j - Z * r + r - 1, r - 1) if N - j >= Z * r else 0
            assert ordered == expected
    assert count == 79707 and len(lo) == len(hi) == 46743
    return lo, hi


@cache
def prices():
    mod = run_path(str(ROOT / "bias/checks/pivot.py"))
    u, l = mod["table"](1, GRID, 55)
    return u, l, mod["SCALE"]


def error(q):
    # Smallest relative allowance for either sign at the most stringent endpoint.
    upper, lower, scale = prices()
    j = GRID * (F(".474") * N - sum(q)) // Z
    assert j >= GRID
    return F(min(upper[j], lower[j]), scale)


def selected(lo):
    return [x for x in sorted(lo) if lo[x] >= UNIT // 10**5]


def show(name, q):
    print(name, "up in 1e-12", -(-q * 10**12 // 1))


def exact(hi, coeff):
    assert coeff[0] == 8 and len(coeff) == 150 and all(type(c) is int for c in coeff)
    terms = [0, 0]
    for x, bound in hi.items():
        value = sum(coeff[j] * c for j, c in costs(x).items())
        terms[value < 0] += abs(value) * bound
    pos, neg = (F(n, 8 * UNIT) for n in terms)
    show("positive composite mass", pos)
    show("negative composite magnitude", neg)
    out = F(3, 8) * pos + neg
    show("maximal prime shift with exact moments", out)
    assert out < F(".988")
    return out


def log_lower(i):
    t = F(1, 2 * i + 1)
    return 2 * sum(t**p / p for p in range(1, 16, 2))


def relaxed(lo, code, other):
    xs = selected(lo)
    assert len(xs) == len(code) == 5020
    assert set(code) == {"-", "+", "*"} and code.count("*") == len(other)
    assert all(type(q) is int for q in other)
    values = iter(other)
    moments = [0] * len(MARKS)
    for x, c in zip(xs, code, strict=True):
        factor = RATE if c == "+" else -(3 * RATE // 8) if c == "-" else next(values)
        assert -3 * RATE <= 8 * factor <= 8 * RATE
        for i, v in costs(x).items():
            moments[i] += factor * lo[x] * v
    total = -moments[0]
    assert total > UNIT * RATE
    # Divide every signed change by total and add unit mass at the prime.
    print(
        "signed composite scale down, floor in 1e-12", total * 10**12 // (UNIT * RATE)
    )
    moments[0] += total
    assert moments[0] == 0
    ratios = []
    for q, value in zip(MARKS, moments, strict=True):
        reference = (
            F("11.790649154902")
            * N
            / (21 * Z)
            * prod(log_lower(i) for i in q)
            / multiplicity(q)
        )
        residual = (N - sum(q) - len(q)) // Z
        assert residual >= 9
        delta = F(8 * abs(value), 3 * total) / reference
        shift = F(2, factorial(residual + 1))
        ratio = (delta + shift) / error(q)
        assert ratio < F(1, 4)
        ratios.append(ratio)
    show("share of tighter one-root allowance", max(ratios))
    print("largest ratio at mark", MARKS[ratios.index(max(ratios))])


def scaled(coeff, exact_cap):
    upper, lower, scale = prices()
    total = reserve = 0
    t = F(1, 9)
    assert 2 * t**17 / (17 * (1 - t * t)) < F(1, 10**15)
    for q, c in zip(MARKS, coeff, strict=True):
        if not q:
            continue
        ref = (
            F("11.790649154907")
            * N
            / (21 * Z)
            * prod(log_lower(i) + F(1, 10**15) for i in q)
            / multiplicity(q)
        )
        residual = (N - sum(q) - len(q)) // Z
        j = GRID * (F(".474") * N - sum(q) - len(q)) // Z
        assert j >= GRID
        bound = F(3, 8) * F(abs(c), 8) * ref
        total += bound * F((upper if c > 0 else lower)[j], scale)
        reserve += bound * F(2, factorial(residual + 1))
    show(
        "maximal prime shift at three percent of one-root errors",
        exact_cap + reserve + F(".03") * total,
    )
    assert exact_cap + reserve + F(".03") * total < F(".9999")


if __name__ == "__main__":
    witness = (ROOT / "direct/model/witness.json").read_bytes()
    print("certificate", sha256(witness).hexdigest())
    coeff, code, other = json.loads(witness)
    lo, hi = enclosures()
    print(
        "interior composite profiles",
        79707,
        "observed classes",
        len(hi),
        "marks",
        len(MARKS),
    )
    scaled(coeff, exact(hi, coeff))
    relaxed(lo, code, other)
