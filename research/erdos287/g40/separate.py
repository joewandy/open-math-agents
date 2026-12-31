"""Finite validation of the incidence calculation. Small cutoffs are deliberate."""
from collections import defaultdict
from itertools import product
from math import isqrt
import sys

sys.path.insert(0, "/src/g40")
from sparse import Transfer, prime, subsets


def factor_top(x):
    for r in range(2, isqrt(x) + 1):
        if x % r == 0:
            return max(r, factor_top(x // r))
    return x


def crossing(a):
    owner = {n: p for p, sites in a.rows.items() for n in sites}
    return {n: (owner[n], owner[n+1]) for n in a.contacts}


def pieces(vertices, edges, cut):
    remaining = set(vertices)
    nxt = defaultdict(set)
    for n, (p, q) in edges.items():
        if n not in cut:
            nxt[p].add(q)
            nxt[q].add(p)
    while remaining:
        part = {min(remaining)}
        frontier = part.copy()
        while frontier:
            frontier = set().union(*(nxt[x] for x in frontier)) - part
            part.update(frontier)
        remaining.difference_update(part)
        yield part


def separate(a, cut, permit_independent=False):
    """Minimum missed contacts for every possible scaled row mass."""
    ed = crossing(a)
    groups = list(pieces(a.rows, ed, cut))
    parts = []
    for G in groups:
        sites = set().union(*(a.rows[p] for p in G))
        pins = sites & a.endpoints
        inner = {n for n, (i, j) in ed.items() if i in G and j in G and n not in cut}
        table = []
        for entries in product(*(a.words[p] for p in G)):
            Y = frozenset().union(*(c for _, c in entries))
            if pins <= Y:
                cost = sum(1 for n in inner if n not in Y and n+1 not in Y)
                table.append((sum(k for k, _ in entries), Y, cost))
        parts.append((sites, table))
    results = {}
    limit = len(ed) + 1
    states = product((0,1,2), repeat=len(cut)) if not permit_independent else [()]
    for state in states:
        # The deliberately broken version acts as if some other part took every demand.
        demand = {n + d for n, d in zip(sorted(cut), state) if d != 2}
        poly = {0: state.count(2)}
        for sites, table in parts:
            pins = sites & demand
            local = {}
            for b, Y, c in table:
                if pins <= Y:
                    local[b] = min(c, local.get(b, limit))
            nxt = {}
            for x, c in poly.items():
                for y, d in local.items():
                    nxt[x+y] = min(nxt.get(x+y, limit), c+d)
            poly = nxt
        for b, c in poly.items():
            results[b] = min(results.get(b, limit), c)
    return results


def reference(a):
    # No orientations and no product support recurrence. Read actual lists in order.
    out = {}
    for pieces0 in product(*(a.words[p] for p in a.rows)):
        sel = a.J.union(*(y for _, y in pieces0))
        if not a.endpoints <= sel:
            continue
        b = sum(t for t, _ in pieces0)
        order = sorted(sel)
        c = sum(max(0, y-x-2) for x, y in zip(order, order[1:]))
        out[b] = min(out.get(b, a.N), c)
    return out


def boundary_controls():
    for a in (Transfer(16,103,(11,13,17,19)), Transfer(50,172,(17,19,23,47,59))):
        answer = reference(a)
        trials = 0
        for cut in subsets(a.contacts):
            assert answer == separate(a, cut)
            trials += 1
        bad = separate(a, set(a.contacts), True)
        assert bad.keys() == answer.keys()
        false = [b for b, v in answer.items() if v > 0 and bad[b] == 0]
        if a.N == 103:
            assert answer[851] == 1 and bad[851] == 0 and answer[440] == 0
        else:
            assert min(answer.values()) == 1
        print("N",a.N,"cuts",trials,"masses",len(answer),"minimum",min(answer.values()),
              "false covers with uncoordinated cuts",len(false),flush=True)


def walk_control(M, cutoff, smooth, depth):
    # Use ordinary row contacts at actual integer sites. Test all starting vertices.
    start = (36*M + 99)//100
    primes = [p for p in range(M//cutoff + 1, M + 1) if prime(p)]
    owner = {n:p for p in primes for n in range(((start+p-1)//p)*p, M+1, p)}
    graph = defaultdict(list)
    edges = {}
    marks = set()
    for n, q in owner.items():
        if n+1 not in owner:
            continue
        r = owner[n+1]
        a, b = n//q, (n+1)//r
        assert q*a+1 == r*b
        edges[n] = (q,r)
        if max(factor_top(a),factor_top(b)) > smooth:
            marks.add(n)
            continue
        graph[q].append((r,a,b))
        graph[r].append((q,b,a))
    assert graph and marks
    # Cache the bounds per distance and use cross multiplication without rounding.
    left = [start**d for d in range(depth+1)]
    right = [(start+1)**d for d in range(depth+1)]
    trials = size = 0
    for node in graph:
        # One path to each vertex, including paths with both signs.
        ratios = {node:(1,1)}
        front = {node}
        for dist in range(1, depth+1):
            layer = set()
            for u in front:
                top, bottom = ratios[u]
                for v, a, b in graph[u]:
                    num, den = top*a, bottom*b
                    x, y = v*den, node*num
                    assert x*left[dist] <= y*right[dist] and y*left[dist] <= x*right[dist]
                    trials += 1
                    if v not in ratios:
                        layer.add(v)
                        ratios[v] = num, den
            front = layer
            if not front:
                break
        size = max(size,len(ratios))
    s = 3
    active = set(graph)
    extra = set()
    vol = 0
    while active:
        u = min(active)
        group = {u}
        while True:
            step = set(group)
            total = 0
            for v in group:
                for w, _, _ in graph[v]:
                    if w in active:
                        total += 1
                        step.add(w)
            new = sum(w in active for v in step for w, _, _ in graph[v])
            if s*new <= (s+1)*total:
                break
            group = step
        boundary = {n for n, (p,q) in edges.items() if n not in marks and
                    p in active and q in active and ((p in group) != (q in group))}
        assert s * len(boundary) <= total
        active -= group
        extra |= boundary
        vol += total
    assert s*len(extra) <= vol <= 2*(len(edges)-len(marks))
    print("N",M,"edges",len(edges),"factor cuts",len(marks),"ball cuts",len(extra),
          "path steps",trials,"max ball",size,"max part",max(map(len,pieces(graph, edges, marks|extra))),flush=True)
    return len(extra)


if __name__ == "__main__":
    boundary_controls()
    assert sum(walk_control(m, k, z, d) for m,k,z,d in (
        (9900,95,13,7), (40000,160,31,8), (80000,240,29,9))) > 0
