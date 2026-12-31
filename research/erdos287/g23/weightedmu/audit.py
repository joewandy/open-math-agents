"""Independent integer enclosure for the fixed signed score.

The trace from levels.cpp is used for comparison only. No C++ curve, cell
price, log weight, or aggregate is an input to the independent enclosure.
"""
import array
import hashlib
import json
import sys
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from functools import cache
from itertools import product
from math import factorial, prod
from pathlib import Path

ROOT = Path("/src/g23/weighted")
PARAMS = (68, 4, 20, 3610)
N, Q, M, _ = PARAMS
T = N*M                         # units for subbin starts and ends
DELTA = Q*M
B = 100000                      # integer level units per subbin
S, Z = B*T, B*DELTA
THETA_ARG = 1900
P = 10**17                      # scale of normalized sieve curves
W = 10**26                      # scale of log masses
J = 8000                        # integration intervals per unit of s
MESH = 400000                   # finer ODE intervals per unit of s
assert J % DELTA == 0 and MESH % J == 0 and Z % MESH == 0
STEP = Z//MESH
SKIP = MESH//J


def unique(items):
    obj = dict(items)
    assert len(obj) == len(items)
    return obj


def read_table():
    raw = (ROOT/"w1900.json").read_bytes()
    assert hashlib.sha256(raw).hexdigest() == (
        "c671dc5a417477952c29fd991447435c612fba68aa9cbaaf1d5081e74be92fa5")
    *args, data = json.loads(raw, object_pairs_hook=unique)
    assert tuple(args) == PARAMS
    rows = {(): 10**6}
    for key, val in data.items():
        x = tuple(int(k) for k in key.split(","))
        assert key == ",".join(map(str, x)) and x == tuple(sorted(x))
        assert 1 <= len(x) <= 5 and Q <= min(x) and max(x) < N
        assert type(val) is int and val and x not in rows
        rows[x] = val
    assert len(rows) == 498
    return rows


def dec(x, digits=12, upper=True):
    value = x*10**digits
    sign = -1 if upper else 1
    n = sign*((sign*value.numerator)//value.denominator)
    a, b = divmod(abs(n), 10**digits)
    return ("-" if n < 0 else "") + f"{a}.{b:0{digits}d}"


@cache
def logarithm(a, w):
    """Directed integer bounds for W log(1+w/a), alternating powers."""
    assert 0 < w <= a//4
    x = Fr(w, a)
    hi = sum((x**k if k % 2 else -x**k)/k for k in range(1, 48))
    lo = hi - x**48/48
    lower = (lo*W).__floor__()
    upper = (hi*W).__ceil__()
    assert 0 < lower <= upper <= lower + 2
    return lower, upper


def curves():
    """Enclose normalized F and f at all knots by directed delayed integration.

    For example, (i+1)U_{i+1}=i*U_i+average(L(s-1)) where U=F/exp(gamma)
    and L=f/exp(gamma). The average is between endpoint values.
    """
    H = MESH
    stop = (5*N*H)//(8*Q)
    assert stop*8*Q == 5*N*H and H % J == 0
    def blank():
        return array.array("q", [0])*(stop+1)
    ul, uh, ll, lh = (blank() for _ in range(4))
    for i in range(H, 2*H+1):
        ul[i] = 2*P*H//i
        uh[i] = (2*P*H+i-1)//i
    for i in range(2*H, stop):
        k = i-H
        ul[i+1] = (i*ul[i] + ll[k])//(i+1)
        uh[i+1] = (i*uh[i] + lh[k+1] + i)//(i+1)
        ll[i+1] = (i*ll[i] + ul[k+1])//(i+1)
        lh[i+1] = (i*lh[i] + uh[k] + i)//(i+1)
        assert 0 <= ll[i+1] <= lh[i+1] <= 2*P
        assert 0 < ul[i+1] <= uh[i+1] <= 2*P
    assert ul[3*H]*3 <= 2*P <= uh[3*H]*3
    print(f"curve steps per unit {H}, quadrature ticks per unit {J}, scale {P}")
    print("maximum normalized curve bracket widths at knots (scale units)",
          max(v-u for u,v in zip(ul,uh)), max(v-u for u,v in zip(ll,lh)))
    return ul, uh, ll, lh


def widths(r):
    return [1]*min(3,r)+[M]*max(0,r-3)


@cache
def law(r):
    """Integer weights for piecewise linear integration over a uniform sum.

    First compute the exact left and right barycentric weights per interval.
    Combine them at shared knots. Keep separate right weights for the kink.
    """
    if not r:
        return 1, (1,), ()
    lengths = [w*(J//DELTA) for w in widths(r)]
    den = factorial(r+1)*prod(lengths)
    shifts = Counter({0: 1})
    for t in lengths:
        shifts.update({x+t: -v for x,v in shifts.items()})

    def cdf(y, power):
        return sum(v*(y-x)**power for x,v in shifts.items() if x < y)

    left, right = [], []
    for k in range(sum(lengths)):
        area = cdf(k+1,r+1)-cdf(k,r+1)
        left.append(area-(r+1)*cdf(k,r))
        right.append((r+1)*cdf(k+1,r)-area)
    assert left == right[::-1] and min(left) > 0
    masses = tuple(a+b for a,b in zip([0]+right,left+[0]))
    assert masses == masses[::-1] and sum(masses) == den
    return den, masses, tuple(right)


def make_integrator():
    ul, uh, ll, lh = curves()

    @cache
    def integrate(r, z):
        """Return upper U and lower L times P*STEP*law(r)[0].

        Exact ODE knot interpolation is conservative by convexity (U)
        and piecewise concavity (L). A bucket crossing 2 uses zero for L.
        """
        _, masses, right = law(r)
        idx, rem = divmod(z, STEP)
        assert Z <= z and idx+SKIP*(len(masses)-1)+1 < len(uh)
        u = d = 0
        for mass in masses:
            u += mass*((STEP-rem)*uh[idx]+rem*uh[idx+1])
            d += mass*((STEP-rem)*ll[idx]+rem*ll[idx+1])
            idx += SKIP
        if r and z < 2*Z:
            i, residue = divmod(2*Z-z, Z//J)
            if residue and i < len(right):
                pos = z//STEP+(i+1)*SKIP
                d -= right[i]*((STEP-rem)*ll[pos]+rem*ll[pos+1])
        assert 0 <= d <= u
        return u, d

    return integrate, ul, lh


# Recompute exact rational constants and the level from the rearranged
# feasibility inequalities. All quantities except the endpoints are in 1/S.
def constants():
    theta = Fr(THETA_ARG, 100000)
    a = 1 - 4*theta - Fr(1,2500)
    b = a+1
    e = b - 7*theta/16
    cap = min(a-Fr(1,3), Fr(662,1000)-16*theta/5)
    assert all((S*x).denominator == 1 for x in (theta, a, b, e, Fr(45,100)))
    return int(S*a), int(S*b), int(S*e), int(S*cap)


ALPHA, BETA, EPS, CAP = constants()
MINIMUM = 45*S//100
COMBINED = min((BETA+3*ALPHA-3*Z)//8, (256*EPS+551*ALPHA-551*Z)//1726)
LIMIT = CAP//B
COMMON = [min(CAP, (BETA-3*h*B)//2, (256*EPS-551*h*B)//624)
          for h in range(LIMIT+1)]
FIRST = [(ALPHA+l*B)//2 for l in range(LIMIT+1)]


def level(low, high):
    """One exact level in 1/S units. No C++ level or row price is used.

    State (l,h,m) stores the interval sum over marked slots allocated to
    the first group, and the complementary support requirement plus h.
    Allocating the next slot to the first group increments m by its upper
    endpoint. Allocating to the complement imposes the whole-prefix test.
    """
    entries = zip(sorted(low, reverse=True), sorted(high, reverse=True))
    frontier = [(0,0,0)]
    demand = total = 0
    for lo,hi in entries:
        total += hi
        trial = total+hi
        if trial > LIMIT:
            return 0, 0, 0
        if trial > demand:
            demand = trial
        for i in range(len(frontier)):
            l,h,m = frontier[i]
            if m+hi <= LIMIT:
                frontier.append((l+lo,h+hi,m+hi))
            if m < trial:
                frontier[i] = (l,h,trial)
    best = best_m = 0
    for l,h,m in frontier:
        common = COMMON[h]
        residual = m-h
        ceiling = min(common, max(FIRST[l], min(COMBINED, ALPHA-residual*B)))
        if ceiling > best and ceiling >= m*B:
            best = ceiling
            best_m = m
        elif ceiling == best and m < best_m:
            best_m = m
    if best < MINIMUM or best < demand*B:
        return 0, 0, 0
    assert best <= CAP and best-total*B >= Z
    return best, best-demand*B, best-max(best_m,demand)*B


def cell_boxes(x):
    options = []
    for a, width in zip(reversed(x), widths(len(x))):
        boxes = []
        for t in range(a*M,(a+1)*M,width):
            lo,hi = logarithm(t,width)
            mean_lo = width*B*W//hi
            assert t*B <= mean_lo <= (t+width)*B
            boxes.append((t,t+width,lo,hi,mean_lo))
        options.append(boxes)
    yield from product(*options)


def accumulate(target, key, low, high):
    target[key][0] += low
    target[key][1] += high


def audit():
    expected = {
        "levels.cpp": "12e69d999c77dd44772bfc2f6c3dee8a88dcc539a832a5b7574369d622dd4538",
        "1900prices-68-4-20-5.dat": "d4c5c6714bc812e776df51d2ea4e21658b63c8775e728003dc104ceb0a3ea1ae",
    }
    for name,digest in expected.items():
        assert hashlib.sha256((ROOT/name).read_bytes()).hexdigest() == digest
    weights = read_table()
    print("input parameters", *PARAMS, "level argument", THETA_ARG)
    print("S Z A B E cap minimum", S, Z, ALPHA, BETA, EPS, CAP, MINIMUM)
    integrate, u_lower, l_upper = make_integrator()
    independent, original, opposite = defaultdict(Fr), defaultdict(Fr), defaultdict(Fr)
    volume = defaultdict(lambda: [Fr(0),Fr(0)])
    kept, dropped, equality, threshold = Counter(), Counter(), Counter(), Counter()
    rows = Counter()
    seen = set()
    compared = finite = lower_tested = 0
    top_margin = low_margin = None
    ties = 0
    s_min, s_max = S, 0
    global_margin, residual_margin = S, S
    forced = crossing = 0
    with open("replay.dat") as prices, open("/tmp/trace.bin","rb") as trace:
        cpp_scale,*parameters = map(int,next(prices).split())
        assert [cpp_scale,*parameters] == [10**14, N, Q, M, 5, THETA_ARG]
        for line in prices:
            cpp_lower,cpp_upper,*bins = map(int,line.split())
            x = tuple(bins)
            assert x == tuple(sorted(x)) and x not in seen
            seen.add(x)
            r = len(x)
            cells = M**min(3,r)
            levels = array.array("I")
            assert levels.itemsize == 4
            levels.fromfile(trace,cells)
            if sys.byteorder != "little":
                levels.byteswap()
            if x not in weights:
                continue
            coeff = weights.pop(x)
            rows[r] += 1
            if r >= 4 and x[-3] == x[-4]:
                ties += 1
            positive = coeff > 0
            assert 0 <= cpp_lower and (not positive or cpp_upper >= 0)
            multiplicity = prod(factorial(v) for v in Counter(x).values())
            den = law(r)[0]*P*STEP
            scale = Fr(abs(coeff), 10**6*W**r*multiplicity)
            full_lo = prod(logarithm(a,1)[0] for a in x)
            full_hi = prod(logarithm(a,1)[1] for a in x)
            accumulate(volume,"all",scale*full_lo,scale*full_hi)
            accumulate(volume,"without_factorials",scale*full_lo*multiplicity,
                       scale*full_hi*multiplicity)
            accumulate(volume,"positive" if positive else "negative",scale*full_lo,scale*full_hi)
            skip_low = skip_high = equal_high = opposite_sum = 0
            grouped = defaultdict(lambda: [0,0])
            for index,box in enumerate(cell_boxes(x)):
                low,high,left,right,mean = zip(*box) if r else ((),(),(),(),())
                v,slack,slack2 = level(low,high)
                assert v == levels[index], (x,box,v,levels[index])
                compared += 1
                vlo, vhi = prod(left), prod(right)
                if not v:
                    assert not positive
                    skip_low += vlo
                    skip_high += vhi
                    dropped[r] += 1
                    continue
                kept[r] += 1
                if slack < global_margin:
                    global_margin = slack
                if slack2 < residual_margin:
                    residual_margin = slack2
                if not slack2:
                    forced += 1
                if not slack:
                    equality[r] += 1
                    equal_high += vhi
                if v == MINIMUM:
                    threshold[r] += 1
                z = v-B*sum(high)
                assert z >= Z
                if z < s_min:
                    s_min = z
                high_tick = v-B*sum(low)
                if high_tick > s_max:
                    s_max = high_tick
                # The logarithmic conditional mean of a coordinate in one interval
                # is its width divided by its log mass. Round the mean s up.
                mean_tick = v-sum(mean)
                assert z <= mean_tick <= high_tick
                knot = (mean_tick+STEP-1)//STEP
                if positive:
                    opposite_sum += vlo*u_lower[knot]
                elif z >= 2*Z:
                    opposite_sum -= vhi*l_upper[knot]
                elif high_tick > 2*Z:
                    crossing += 1
                    opposite_sum -= vhi*l_upper[(high_tick+STEP-1)//STEP]
                bucket = grouped[z]
                bucket[0] += vlo
                bucket[1] += vhi
            assert index+1 == cells and (cpp_upper == -1) == (skip_high != 0)
            log_lo = sum(pair[0] for pair in grouped.values())
            log_hi = sum(pair[1] for pair in grouped.values())
            assert log_lo+skip_low <= full_hi and log_hi+skip_high >= full_lo
            accumulate(volume,"retained",scale*log_lo,scale*log_hi)
            accumulate(volume,"skipped",scale*skip_low,scale*skip_high)
            accumulate(volume,"edge_upper",Fr(0),scale*equal_high)
            upper = lower = 0
            for z,(a,b) in grouped.items():
                u,l = integrate(r,z)
                upper += u*b
                lower += l*a
            # Compare unsigned prices before applying the coefficient,
            # multiplicity or 1/delta. Watch both sides for all rows.
            row_lower = Fr(lower,den*full_hi)
            row_upper = Fr(upper,den*full_lo)
            dl = row_lower-Fr(cpp_lower,cpp_scale)
            assert dl >= 0, ("lower not separately certified",x,dec(dl,16))
            low_margin = dl if low_margin is None else min(low_margin,dl)
            lower_tested += 1
            if cpp_upper >= 0:
                du = Fr(cpp_upper,cpp_scale)-row_upper
                assert du >= 0, ("upper not separately certified",x,dec(du,16))
                top_margin = du if top_margin is None else min(top_margin,du)
                finite += 1
            factor = Fr(N,Q)*scale
            signed_upper = factor*Fr(upper if positive else -lower,den)
            signed_lower = factor*Fr(opposite_sum,P)
            assert signed_lower <= signed_upper
            independent[r] += signed_upper
            opposite[r] += signed_lower
            original[r] += factor*Fr(cpp_upper*full_hi if positive else -cpp_lower*full_lo,
                                     cpp_scale)
        assert not trace.read(1)
    assert not weights
    assert len(seen) == 2082 and sum(rows.values()) == 498
    assert compared == 3279081 and compared == sum(kept.values())+sum(dropped.values())
    print("levels compared",compared,"lower prices checked",lower_tested,
          "finite upper prices checked",finite)
    print("minimum price slack (lower, upper)",dec(low_margin,16,False),
          dec(top_margin,16,False))
    print("r  rows      kept  dropped   support_eq  minimum   separate upper        C++ upper")
    for r in range(6):
        print(f"{r} {rows[r]:5} {kept[r]:9} {dropped[r]:8} {equality[r]:12} {threshold[r]:8} "
              f"{dec(independent[r]):>17} {dec(original[r]):>18}")
    print("parameter range on retained cells", Fr(s_min,Z), Fr(s_max,Z))
    print("minimum global and selected joint support slack in 1/S units",
          global_margin, residual_margin)
    print("forced joint support equalities",forced,"negative cells crossing s=2",crossing)
    print("tied across third bin",ties,"distinct integrations",integrate.cache_info().currsize)
    print("absolute logarithmic volumes before 1/delta")
    for label,(lo,hi) in volume.items():
        assert 0 <= lo <= hi
        print(label,dec(lo,20,False),dec(hi,20))
    lo,hi = volume["all"]
    print("nonempty",dec(lo-1,20,False),dec(hi-1,20))
    print("absolute change per level perturbation at most",dec(2*Fr(N,Q)**2*hi))
    print("independent mu lower",dec(sum(opposite.values()),18,False))
    for label,values in [("independent",independent),("C++ reconstruction",original)]:
        total = sum(values.values())
        print(label,"mu upper",dec(total,18))
    assert lower_tested == 498 and finite == 491
    assert Fr(32634,10000) < sum(opposite.values()) <= sum(independent.values())
    assert sum(independent.values()) < Fr(32647,10000)
    assert sum(original.values()) < Fr(32663,10000)
    assert Fr(29945,10000) < lo <= hi < Fr(29946,10000)
    print("PASS: all supported levels and all available prices verified")


if __name__ == "__main__":
    assert __debug__
    audit()
