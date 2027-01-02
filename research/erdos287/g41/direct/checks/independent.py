# Independent numerical cross-check using polarized sums, unrestricted partitions and Eulerian numbers.
import json
import math
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from pathlib import Path

import numpy as np

p = Path("/src/g41/direct/checks/marks.json").read_bytes()
assert (
    sha256(p).hexdigest()
    == "5df40567d1bff4e8032c256e1d8f339344395256f0498f27918897548f299ebb"
)
n, cut, b, scale, cap, base, c = json.loads(p)
assert [n, cut, b, scale, cap, base] == [65, 4, 0.474, 4.22, 18, 100000000]
rows = {tuple(map(int, key.split(","))) if key else (): v for key, v in c.items()}
assert len(rows) == 150
assert max(sum(i + 1 for i in key) for key in rows) == 26
assert all(4 <= x <= 16 for key in rows for x in key)
assert rows[()] == base

# Independent evaluation of model using vectorized reverse summation.
real = np.longdouble
g, k = 640, 512
idx = np.arange(100 * g, dtype=real)
safe = np.maximum(idx, 1)
weight = (idx + 1) / safe * (1 + real("1e-12"))
tail = real(3 * 101 * g) / 100 / 2 ** real(99)


def apply(z, start):
    d = weight[g:] * z[:-g]
    y = np.ones_like(z)
    y[g:] = (tail + d[::-1].cumsum()[::-1]) / idx[g:]
    if start == 2:
        y[: 2 * g] = 1
        y = np.minimum(y, 1)
    return y


neg = np.ones_like(idx)
for iteration in range(70):
    nxt = apply(apply(neg, 1), 2)
    if np.max(abs(nxt - neg)) < real("1e-22"):
        break
    neg = nxt
pos = apply(neg, 1)
assert np.max(pos[g:]) < 10
print(
    "alternate numerical recurrence stopped at",
    iteration,
    "max",
    np.max(pos[g:]),
    "min s",
    (real(".474") * 65 - 26) / 4,
)
# Non-packed numerical convolution over independently integrated cells.
l0 = real("11.790649154907") * 65 / 84
l1 = real("11.790649154902") * 65 / 84
grid = {
    i: np.log1p(1 / np.arange(i * k, (i + 1) * k, dtype=real)) for i in range(4, 17)
}
vol = main = error = real(0)
for key, num in rows.items():
    h = (
        real(num)
        / base
        / math.prod(math.factorial(cnt) for cnt in Counter(key).values())
    )
    lam = l0 if num > 0 else l1
    vol += abs(h) * l0 * math.prod(np.log1p(real(1) / i) for i in key)
    main += h * lam * math.prod(np.log1p(real(1) / i) for i in key)
    v = np.array([1], dtype=real)
    for i in key:
        v = np.convolve(v, grid[i])
    ix = (
        (474 * 65 * k - 1000 * (sum(key) * k + len(key) + np.arange(len(v))))
        * g
        // (4000 * k)
    )
    assert min(ix) >= g
    values = (pos if num > 0 else neg)[ix]
    error += l0 * abs(h) * np.dot(values, v)
print("direct", vol, main, error)


def match(x, u):
    u = real(u)
    assert u >= x - 2e-14 and u <= x + 1.02e-12, (x, u)


match(vol, "21.211917342654")
match(main, "3.625637796248")
match(error, "0.325387223689")
price = main + error + real("0.00000441")
match(price, "3.951029429936")
print("full transfer", price, flush=True)


# Partition all integers 50..65 by descending recursion with no slot count prescribed.
def parts(n, imax=65):
    if n == 0:
        yield ()
    for j in range(min(n, imax), 3, -1):
        for x in parts(n - j, j):
            yield x + (j,)


# normalized section volume from Eulerian recursion, avoids alternating sums
@lru_cache(None)
def euler(n, k):
    if k < 0 or k >= n:
        return 0
    if n == 1:
        return 1
    return (n - k) * euler(n - 1, k - 1) + (k + 1) * euler(n - 1, k)


# choose a uniform random vertex, condition on which status the final coordinate has
@lru_cache(210000)
def mean_vertex(x, j):
    if not x:
        return F(1)
    n = len(x)
    y = x[-1]
    a = mean_vertex(x[:-1], j) * (n - j) / y if j < n else 0
    b = mean_vertex(x[:-1], j - 1) * j / (y + 1) if j else 0
    return (a + b) / n


checks = [(Counter(key), c) for key, c in rows.items()]
num = [0, 0]
loss = [0, 0]
byr = [F(0)] * 17
good = [F(0)] * 17


def mark(count):
    sc = 0
    for slots, c in checks:
        factor = c
        for x, w in slots.items():
            factor *= math.comb(count[x], w)
            if not factor:
                break
        sc += factor
    return sc


for s in range(50, 66):
    for p in parts(s):
        r = len(p)
        j = 65 - s
        if r < 2 or j >= r:
            continue
        num[int(s < 65)] += 1
        f = Counter(p)
        E = mark(f)
        mult = math.prod(math.factorial(v) for v in f.values())
        vol = F(euler(r - 1, j - 1), math.factorial(r - 1))
        if E < 0:
            loss[int(s < 65)] += 1
            byr[r] += (
                F(-E * 65, base * mult) * (vol + F(65, 10**30)) * mean_vertex(p, j)
            )
        elif E > 0:
            good[r] += (
                F(E * 65 * r**r, base * mult * math.prod(i * r + j for i in p)) * vol
            )
assert num == [21580, 79707] and loss == [5714, 21393]
print("profiles", num, loss)
for r in range(2, 17):
    print(r, float(byr[r]), float(good[r]))
nu = sum(byr)
print("negative independently", float(nu), "positive lower", float(sum(good)))
assert F("0.042422055551") < nu < F("0.042422055552")
# prior rounded upper inputs
mu = F("3.951029429936")
P = mu + F("4.22") * nu + F("0.000001")
T = F("35.0834264")
H = F(".99999") * T
R = 1 + P * T * T / (11 * H)
required = P - (F("11.851648") - 1) * 11 * H / (T * T)
needed = 1 + (P - F(".728")) * T * T / (11 * H)
print(
    "P",
    float(P),
    "R",
    float(R),
    "required",
    float(required),
    "J/H at .728",
    float(needed),
)
assert needed < F("11.85062") < F("11.8516") and F(".72767") < required < F(".72768")
assert (29 - R) / 210 > F(".070607009973")
assert F(".99992") * F("35.0834257") + F(".47397") > 3 * F(".99999") * F("11.851648")
print("independent arithmetic checks passed")
