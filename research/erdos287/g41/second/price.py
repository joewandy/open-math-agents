"""Directed price bound for the fixed, signed assignment trace."""
from array import array
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import product
from json import loads
from math import comb, factorial, lcm, prod
from pathlib import Path
from struct import iter_unpack


H = 50_000                 # grid for s
K = H // 80                # width of a twentieth of a bin in grid units
P = 10**18                 # sieve curves
W = 10**24                 # logarithmic masses
UNIT = 10**8               # signed coefficients
BINS = 68
MAX_MARKS = 5
COMMON = factorial(MAX_MARKS)
TRACE = "4ca636cd08f55478c0e4625696f05a0bf368b4fa0630710038edd1c4101e4483"
SIGNED = "72d2434ccad118bf6b0f1a9fc40df77836e2181b30c1e6c70eb4ef7b0acbd809"


def ceildiv(n, d):
    return -((-n) // d)


def upper(q):
    v = (q * P).__ceil__()
    return f"{'-' if v < 0 else ''}{abs(v)//P}.{abs(v)%P:018d}"


def unique(pairs):
    d = dict(pairs)
    assert len(d) == len(pairs)
    return d


def read_marks():
    raw = (Path(__file__).parents[1] / "assign/signed.json").read_bytes()
    assert sha256(raw).hexdigest() == SIGNED
    n, q, b, penalty, cap, unit, data = loads(raw, parse_float=Q, object_pairs_hook=unique)
    assert (n, q, b, penalty, cap, unit) == (68, 4, Q(5745, 10000), Q(358, 100), 17, UNIT)
    out = {}
    for key, c in data.items():
        x = tuple(map(int, key.split(","))) if key else ()
        assert key == ",".join(map(str, sorted(x)))
        assert len(x) <= MAX_MARKS and all(4 <= j < cap for j in x)
        assert type(c) is int and c
        out[x] = c
    assert out[()] == unit
    print("rows by degree", sorted(Counter(map(len, out)).items()))
    return out


def repeats(x):
    return prod(map(factorial, Counter(x).values()))


@cache
def mass(i, positive):
    # Alternating bounds on log(1 + 1/i), downward for a subtraction.
    assert i >= 80
    odd = sum(Q((-1)**(j+1), j * i**j) for j in range(1, 16))
    if positive:
        return (W * odd).__ceil__()
    return (W * (odd - Q(1, 16 * i**16))).__floor__()


@cache
def segments(bin_id, positive):
    return tuple((j + 1, mass(20 * bin_id + j, positive)) for j in range(20))


@cache
def extra(bins, positive):
    # Additional subdivisions for integration only. Index by distance of
    # the refined top from the coarse top in units of one twentieth.
    if not bins:
        return {0: 1}
    weights = defaultdict(int)
    for j, a in segments(bins[0], positive):
        for k, b in extra(bins[1:], positive).items():
            weights[20 - j + k] += a*b
    return dict(weights)


def collect(marks):
    raw = Path("/tmp/levels.bin").read_bytes()
    assert sha256(raw).hexdigest() == TRACE
    levels = iter_unpack("<I", raw)
    seen = Counter()
    volume = Q(0)
    # (degree, sign, minimum argument in grid steps) -> outward mass.
    costs = [{True: defaultdict(int), False: defaultdict(int)} for _ in range(MAX_MARKS+1)]
    assert K * 80 == H and H * 160 == 8_000_000
    for x, c in marks.items():
        r, positive = len(x), c > 0
        scale = abs(c) * (COMMON // repeats(x))
        assert scale * repeats(x) == COMMON * abs(c)
        volume += Q(scale * prod(sum(w for _, w in segments(i, True)) for i in x),
                    COMMON * UNIT * W**r)
        # First three positions of descending labelled row. The last index
        # is fastest. Keep each emitted level fixed for all further refinements.
        descending = x[::-1]
        active, tail = descending[:3], descending[3:]
        anchor = 20 * (sum(x) + len(tail))
        partial = defaultdict(int)
        for block in product(*(segments(i, positive) for i in active)):
            v, = next(levels)
            assert 0 < v <= 78_132_000 and v % 160 == 0
            seen[v] += 1
            k = v // 160 - K * (anchor + sum(j for j, _ in block))
            assert H <= k and k + K*(len(active) + 20*len(tail)) <= 10*H
            partial[k] += prod(w for _, w in block)
        target = costs[r][positive]
        suffix = extra(tail, positive)
        assert sum(suffix.values()) == prod(sum(w for _, w in segments(i, positive))
                                             for i in tail)
        for k, a in partial.items():
            for j, b in suffix.items():
                target[k + K*j] += scale*a*b
        assert sum(partial.values()) == prod(sum(w for _, w in segments(i, positive))
                                             for i in active)
    assert next(levels, None) is None
    print("cells", sum(seen.values()), "distinct levels", len(seen),
          "extremes", min(seen), max(seen))
    assert volume < Q(3021, 1000)
    print("absolute volume upper", upper(volume))
    return costs


def sieve():
    # Trapezoid recurrence for the delayed derivatives of sU and sL.
    hi_u, lo_u, hi_l, lo_l = (array("q", [0]) * (10*H + 1) for _ in range(4))
    for i in range(H, 2*H + 1):
        lo_u[i] = 2*P*H // i
        hi_u[i] = ceildiv(2*P*H, i)
    # Twice the absolute panel error after rescaling by H*P.
    guard = ceildiv(2*P, 3*H*H)
    for i in range(2*H, 10*H):
        j, d = i - H, 2*(i+1)
        hi_u[i+1] = ceildiv(2*i*hi_u[i] + hi_l[j] + hi_l[j+1] + guard, d)
        lo_u[i+1] = (2*i*lo_u[i] + lo_l[j] + lo_l[j+1]) // d
        hi_l[i+1] = ceildiv(2*i*hi_l[i] + hi_u[j] + hi_u[j+1], d)
        lo_l[i+1] = (2*i*lo_l[i] + lo_u[j] + lo_u[j+1] - guard) // d
        assert 0 <= lo_l[i+1] <= hi_l[i+1] <= 2*P
        assert 0 <= lo_u[i+1] <= hi_u[i+1] <= 2*P
    print("grid", H, "max knot width in 1e-18",
          max(max(a-b for a, b in zip(u, l)) for u, l in [(hi_u, lo_u), (hi_l, lo_l)]))
    return {True: hi_u, False: array("q", (-x for x in lo_l))}


def average(data):
    # One discrete uniform on 0,...,K-1, with upward signed rounding.
    s = sum(data[:K-1])
    out = array("q")
    for a, b in zip(data, data[K-1:]):
        s += b
        out.append(ceildiv(s, K))
        s -= a
    return out


def eulerian(n):
    # Counts for floor of a sum of n independent unit uniforms.
    row = [1]
    for m in range(2, n+1):
        row = [(j+1)*x + (m-j)*y for j, (x, y) in
               enumerate(zip(row + [0], [0] + row))]
    assert len(row) == n and sum(row) == factorial(n)
    return row


def direct(marks):
    costs = collect(marks)
    grids = sieve()
    mu = Q(0)
    for r, signs in enumerate(costs):
        weights = eulerian(r+1)
        total = 0
        for positive, sparse in signs.items():
            if r:
                grids[positive] = average(grids[positive])
            a = grids[positive]
            for k, value in sparse.items():
                assert H <= k and k + r < len(a)
                total += value * sum(w*a[k+j] for j, w in enumerate(weights))
        part = Q(17*total, P * COMMON * UNIT * W**r * factorial(r+1))
        print("degree", r, "signed upper", upper(part))
        mu += part
    print("mu upper", upper(mu))
    print("using nu <= .035254, joint upper", upper(mu + Q(3511,1000)*Q(35254,10**6) + Q(5,10000)))
    return mu


def profiles(size=0, low=4, x=()):
    # One traversal over increasing partitions, including boundary slices.
    if len(x) >= 2 and size + len(x) > BINS:
        yield x
    for a in range(low, BINS-size+1):
        yield from profiles(size+a, a, x+(a,))


@cache
def choices(a, n):
    return tuple(((a,)*j, comb(n, j)) for j in range(min(n, MAX_MARKS)+1))


def signed_loss(x, marks):
    grouped = Counter(x)
    def sub(i, y, weight):
        if i == len(parts) or len(y) == MAX_MARKS:
            return weight * marks.get(y, 0)
        total = 0
        for z, factor in parts[i]:
            if len(z)+len(y) > MAX_MARKS:
                break
            total += sub(i+1, y+z, weight*factor)
        return total
    parts = [choices(a, n) for a, n in grouped.items() if a <= 16]
    return max(0, -sub(0, (), 1))


def vertex(x, j):
    # Multiply x_i/(1+x_i) by one common denominator, then use Newton's
    # identities for the elementary symmetric mean of order j.
    d = lcm(*(a+1 for a in x))
    z = [d*a//(a+1) for a in x]
    e, sums = [1], []
    for k in range(1, j+1):
        sums.append(sum(t**k for t in z) * (-1)**(k-1))
        v = sum(a*b for a, b in zip(reversed(e), sums))
        assert v > 0 and v % k == 0
        e.append(v//k)
    return e[j], prod(x) * d**j * comb(len(x), j)


def density(r, j):
    # (r-1)! times the cube density at j+t. Keep only positive Taylor
    # terms to bound the displacement on 0 <= t <= 68/10^10.
    coef = [comb(r-1, k) * sum((-1)**a * comb(r, a) * (j-a)**(r-1-k)
                              for a in range(j+1)) for k in range(r)]
    assert coef[0] == (eulerian(r-1)[j-1] if j else 0)
    return (Q(coef[0], factorial(r-1)),
            sum(Q(max(0, coef[k]), factorial(r-1)) * Q(68, 10**10)**k
                for k in range(1, r)))


def reversed_cost(marks):
    ordered, count, negative = Counter(), Counter(), Counter()
    mass = defaultdict(int)
    precision = 10**30
    max_loss = max_first = 0
    for x in profiles():
        r, j = len(x), BINS-sum(x)
        assert 0 <= j < r
        ordered[r, j] += factorial(r)//repeats(x)
        count[int(j > 0)] += 1
        loss = signed_loss(x, marks)
        if not loss:
            continue
        assert r >= 4 and 100*(x[0]+1) <= 24*BINS
        max_loss, max_first = max(max_loss, loss), max(max_first, x[0])
        negative[int(j > 0)] += 1
        num, den = vertex(x, j)
        mass[r, j] += ceildiv(precision * BINS * loss * num,
                              UNIT * repeats(x) * den)
    base = drift = Q(0)
    for r in range(2, BINS//4 + 1):
        for j in range(r):
            room = BINS-j-4*r
            assert ordered[r, j] == (comb(room + r-1, r-1) if room >= 0 else 0)
            p, err = density(r, j)
            a = Q(mass[r, j], precision)
            base += p*a
            drift += err*a
    print("profiles on face and in interior", (count[0], count[1]),
          "negative", (negative[0], negative[1]))
    print("max loss in table units", max_loss, "max first negative bin", max_first)
    print("nu(1) upper", upper(base), "upward allowance on vertex envelope", upper(drift))
    print("nu(t) upper", upper(base+drift))
    return base+drift


if __name__ == "__main__":
    assert __debug__
    marks = read_marks()
    mu = direct(marks)
    nu = reversed_cost(marks)
    joint = mu + Q(3511, 1000)*nu + Q(5, 10000)
    print("joint upper", upper(joint))
    assert mu <= Q(3273362, 10**6)
    assert nu <= Q(35254, 10**6)
    assert joint < Q(3398, 1000)
