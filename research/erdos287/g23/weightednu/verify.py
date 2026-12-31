"""Independent rational certificate for the negative part of w1900."""
import hashlib
import json
import math
import os
import sys
from collections import Counter
from functools import cache, lru_cache
from itertools import combinations_with_replacement
from operator import mul
from pathlib import Path

ROOT = Path("/src/g23")
N = 68
Q = 4
UNIT = 10**6
POWER = 10
DIGITS = 20
SCALE = 10**DIGITS
EXPECTED = 'c671dc5a417477952c29fd991447435c612fba68aa9cbaaf1d5081e74be92fa5'
SOURCE = ROOT / "weighted/w1900.json"


def load_table():
    def check_duplicates(pairs):
        assert len(pairs) == len(dict(pairs))
        return dict(pairs)

    raw = SOURCE.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    assert digest == EXPECTED
    print("w1900.json", digest)
    n, q, m, h, data = json.loads(raw, object_pairs_hook=check_duplicates)
    assert (n, q, m, h) == (N, Q, 20, 3610)
    table = {(): UNIT}
    for key, value in data.items():
        bins = tuple(map(int, key.split(",")))
        assert key == ",".join(map(str, bins)) and bins == tuple(sorted(bins))
        assert type(value) is int and 0 < abs(value) <= UNIT
        assert Q <= bins[0] <= bins[-1] <= 17 and 1 <= len(bins) <= 5
        assert bins not in table
        table[bins] = value
    print("nonempty keys", len(data), "by length", sorted(Counter(len(b) for b in table if b).items()))
    return table


def test_values(table):
    # Transpose the subset transform. Each mark may be present at any
    # selected occurrences of its bin. Bins above 17 never contribute.
    suffixes = {b[i:] for b in table for i in range(len(b) + 1)}

    @cache
    def add(prefix, marked):
        if not prefix:
            return table.get(marked, 0)
        b = prefix[-1]
        rest = prefix[:-1]
        key = (b,) + marked
        return add(rest, marked) + (add(rest, key) if key in suffixes else 0)

    def evaluate(bins):
        return add(tuple(b for b in bins if b <= 17), ())
    return evaluate


def grouped_values(table):
    # Independent calculation by the multiplicity of each marked bin.
    def encode(counts):
        return sum(1 << b for b in counts)

    rows = []
    for mark, value in table.items():
        counts = Counter(mark)
        rows.append((encode(counts), tuple(counts.items()), value))

    def evaluate(bins):
        counts = Counter(bins)
        mask = encode(counts)
        result = 0
        for needed, groups, value in rows:
            if needed & mask == needed:
                for b, count in groups:
                    value *= math.comb(counts[b], count)
                result += value
        return result
    return evaluate


def profiles(r, k):
    # Partition N-k into precisely r bins >= Q.
    def go(left, length, floor):
        if length == 1:
            yield (left,)
        else:
            for b in range(floor, left // length + 1):
                for suffix in go(left-b, length-1, b):
                    yield (b,) + suffix
    if N-k >= r*Q:
        yield from go(N-k, r, Q)


@cache
def endpoints(b):
    # Polynomial numerator D^POWER * (1 - ((1-2*y)/D)^POWER)/(b+y).
    # Taylor derivatives at 0 and the negatives of those at 1.
    D = 2*b+1

    def derivatives(sign):
        return tuple(
            sign * 2 * (-2)**t * sum(
                D**(POWER-1-a) * math.perm(a, t) * sign**(a-t)
                for a in range(t, POWER)
            )
            for t in range(POWER)
        )
    edges = derivatives(1), derivatives(-1)
    # Verify the two degree-POWER identities at POWER+1 distinct points.
    for shift, edge in enumerate(edges):
        assert all(a % math.factorial(i) == 0 for i, a in enumerate(edge))
        for y in range(POWER+1):
            poly = sum((a // math.factorial(i)) * (y-shift)**i
                       for i, a in enumerate(edge))
            assert (-1)**shift * (b+y)*poly == D**POWER - (1-2*y)**POWER
    return edges


@lru_cache(maxsize=1024)
def prefix_coefficients(bins):
    # Entry [j][l] is the coefficient after j upper-face shifts,
    # total Taylor derivative order l. All denominators are external.
    if not bins:
        return ((1,),)
    left, right = endpoints(bins[-1])
    m = len(bins)
    out = [[0]*(m*(POWER-1)+1) for _ in range(m+1)]
    for j, row in enumerate(prefix_coefficients(bins[:-1])):
        base = out[j]
        shifted = out[j+1]
        for t, (a, b) in enumerate(zip(left, right)):
            for i, v in enumerate(row, t):
                base[i] += a*v
                shifted[i] += b*v
    return out


@cache
def kernel(r, k):
    # Factor out (POWER*r-1)! to keep slice evaluations integral.
    assert k > 0
    result = [k**(POWER*r-1)]
    for t in range(POWER*r-1, r-1, -1):
        result.append(result[-1]*t//k)
    result.reverse()
    factor = math.factorial(POWER*r-1)
    assert all(v*math.factorial(i) == factor*k**i for i, v in enumerate(result, r-1))
    return result


@cache
def last_factor(r, k, b):
    # Apply the last endpoint expansion directly to the integration
    # weights. The prefix coefficients will be dotted against these.
    out = [0]*((r-1)*(POWER-1)+1)
    for shift, edge in enumerate(endpoints(b)):
        if k <= shift:
            continue
        weights = kernel(r, k-shift)
        for t, v in enumerate(edge):
            for i in range(len(out)):
                out[i] += v*weights[i+t]
    return out


def integral(bins, k):
    r = len(bins)
    return sum(sum(map(mul, row, last_factor(r, k-j, bins[-1])))
               for j, row in enumerate(prefix_coefficients(bins[:-1])) if j < k)


def multiplicity(bins):
    return math.prod(math.factorial(m) for m in Counter(bins).values())


def compositions(total, r):
    if not r:
        return int(total == 0)
    excess = total - r*Q
    return 0 if excess < 0 else math.comb(excess+r-1, r-1)


def ordered_sum(total, r, table):
    # Count all marked subsets first, filling the other coordinates
    # by unrestricted ordered compositions. Independent of test_values.
    return sum(
        value * (math.perm(r, len(mark)) // multiplicity(mark))
        * compositions(total-sum(mark), r-len(mark))
        for mark, value in table.items() if len(mark) <= r
    )


def round_up(num, den):
    assert num >= 0 and den > 0
    return (num + den - 1) // den


def decimal(a):
    return "%d.%0*d" % (a//SCALE, DIGITS, a%SCALE)


def check_support(table, f):
    assert {m[0] for m in table if len(m) == 1} == set(range(Q, 18))
    # All contributing marks use bins 4..17. Check the empty, singleton
    # and two-occurrence cases with their multiplicities by direct sums.
    for size in range(3):
        values = []
        for b in combinations_with_replacement(range(Q, 18), size):
            value = UNIT + sum(table.get((i,), 0) for i in b)
            if size == 2:
                value += table.get(b, 0)
            assert value == f(b) and value >= 0
            values.append(value)
        print("active occurrences", size, "profiles", len(values), "min scaled value", min(values))


class Zone:
    """Statistics for k=0, 0<k<r, or k=r, separately."""
    def __init__(self):
        self.profiles = self.negative = self.ordered_negative = 0
        self.min_marked = self.min_length = N
        self.bin_end = self.max_e = self.max_abs = 0

    def record(self, bins, value, ordered):
        self.profiles += 1
        self.max_abs = max(self.max_abs, abs(value))
        if value < 0:
            self.negative += 1
            self.ordered_negative += ordered
            self.min_marked = min(self.min_marked, sum(i <= 17 for i in bins))
            self.min_length = min(self.min_length, len(bins))
            self.bin_end = max(self.bin_end, bins[0] + 1)
            self.max_e = max(self.max_e, -value)

    def report(self, name):
        assert self.min_length == 4 and self.min_marked == 3 and self.bin_end == 16
        assert self.max_abs == self.max_e
        print(name, self.profiles, self.negative, self.ordered_negative,
              self.min_marked, self.min_length, self.bin_end, self.max_e, self.max_abs)


def compute_row(r, table, f, grouped, zones):
    lower = upper = perturb = cube = 0
    factor = math.factorial(r*POWER-1)
    for k in range(r+1):
        zone = zones[0 if k == 0 else 2 if k == r else 1]
        total = N-k
        count = signed = 0
        volume = sum((-1)**i * math.comb(r, i) * (k-i)**(r-1) for i in range(k))
        assert (volume > 0) if 0 < k < r else (volume == 0)
        for bins in profiles(r, k):
            mult = multiplicity(bins)
            ordered = math.factorial(r) // mult
            value = f(bins)
            assert value == grouped(bins)
            zone.record(bins, value, ordered)
            count += ordered
            signed += ordered*value
            if value >= 0:
                continue
            assert r >= 4 and bins[2] <= 17
            # A uniform Lipschitz constant also accounts for profiles
            # whose slices only enter after perturbing the total.
            perturb += round_up(2*N*N*(-value)*SCALE, UNIT*mult*math.prod(bins))
            if k == 0 or k == r:
                continue
            num = integral(bins, k)
            denoms = [(2*b+1)**POWER for b in bins]
            dlow = math.prod(denoms)
            dhigh = math.prod(d-1 for d in denoms)
            # Cross-check positivity and both crude geometric bounds.
            scaled = volume * (factor // math.factorial(r-1))
            assert num > 0
            assert num*math.prod(bins) <= scaled*dlow
            assert num*math.prod(r*b+k for b in bins) >= scaled*dhigh*r**r
            t = (-value)*N*num*SCALE
            u = UNIT * mult * factor
            lower += t//(u*dlow)
            upper += round_up(t, u*dhigh)
        assert count == compositions(total, r)
        assert signed == ordered_sum(total, r, table)
        cube += count*volume
    assert cube == (N-r*Q)**(r-1)
    return lower, upper, perturb


def main():
    if not __debug__:
        raise RuntimeError("Assertions are required")
    assert os.geteuid() != 0 and sys.flags.isolated and sys.dont_write_bytecode
    print("python", sys.version.split()[0], "isolated non-root")
    for file in (ROOT.parent / "sandbox.sh", Path(__file__)):
        print(file.name, hashlib.sha256(file.read_bytes()).hexdigest())
    assert POWER > 0 and POWER%2 == 0
    table = load_table()
    f = test_values(table)
    grouped = grouped_values(table)
    check_support(table, f)
    print("power", POWER, "grid digits", DIGITS)
    zones = [Zone() for _ in range(3)]
    print("r negative(k=0) negative(0<k<r) negative(k=r) lower upper")
    total = [0]*3
    for r in range(2, N//Q + 1):
        old = [z.negative for z in zones]
        row = compute_row(r, table, f, grouped, zones)
        negative = [z.negative - a for z, a in zip(zones, old)]
        print(r, *negative, *map(decimal, row[:2]), flush=True)
        total = [a+b for a,b in zip(total, row)]
    print("range profiles negative ordered_negative min_marked min_r max_end*68 max_E*1e6 max_abs_A*1e6")
    for z, label in zip(zones, ("k=0", "0<k<r", "k=r")):
        z.report(label)
    lo, mid, hi = zones
    assert [z.ordered_negative for z in zones] == [145624690, 353718757, 5739806]
    assert [z.profiles for z in zones] == [31498, 120290, 12456]
    assert [z.negative for z in zones] == [9403, 37446, 3422]
    assert [z.max_e for z in zones] == [3336664604, 2283698144, 579758121]
    # Sorted extremal profiles witness each maximum of E.
    assert f((4,)*17) == -lo.max_e
    assert f((4,)*14 + (5, 5)) == -mid.max_e
    assert f((4,)*10 + (5,)*3) == -hi.max_e
    # Exactly three marked occurrences and the maximal bin endpoint.
    assert all(f((15, 15, 15, last)) == -125000 for last in (19, 20, 22, 23))
    print("negative counts for 1<t<1+1/68, 1-1/68<t<1, both sides",
          mid.negative+lo.negative, mid.negative+hi.negative, sum(z.negative for z in zones))
    assert mid.negative + lo.negative == 46849
    assert mid.negative + hi.negative == 40868
    assert sum(z.negative for z in zones) == 50271
    lower, upper, lip = total
    print("nu(1)", decimal(lower), decimal(upper))
    print("Lipschitz upper", decimal(lip))
    bound = upper + round_up(lip, 10**10)
    print("nu(t) upper for |t-1| <= 1/10^10", decimal(bound))
    assert 42397343222*SCALE < lower*10**12 <= upper*10**12 < 42397343226*SCALE
    assert lip < 43*SCALE and bound*10**9 < 42397348*SCALE
    print("checked nu(1) < 0.042397343226 and nu(t) < 0.042397348 on the stated interval")


if __name__ == "__main__":
    main()
