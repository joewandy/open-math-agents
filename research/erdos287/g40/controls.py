"""Finite falsification. The expected tables use direct integer clearing."""
import json
from fractions import Fraction as F
from itertools import combinations, product
from math import lcm
import sys

sys.path.insert(0, "/src/g40")
from sparse import Transfer, mass, misses, subsets


def legal_by_clearing(a):
    # No modular inverses and no use of the solver's list of allowed masks.
    table = {}
    for p, row in a.rows.items():
        H = lcm(*row)
        table[p] = [C for C in subsets(row) if sum(H//n for n in C) % p == 0]
    return table


def reference(a, table):
    H = lcm(*a.T)
    ref = []
    for pieces in product(*table.values()):
        Y = frozenset().union(*pieces)
        ref.append((Y, F(sum(H//n for n in Y), H)))
    return ref


def compare(a, ref, grid, O):
    assert set(O) <= a.J
    ordinary = a.J - set(O)
    H = lcm(grid, *a.I)
    base = F(sum(H//n for n in ordinary), H)
    expected = set()
    for Y, val in ref:
        chosen = ordinary | Y
        if not a.endpoints <= chosen:
            continue
        seq = sorted(chosen)
        if any(j-i >= 3 for i, j in zip(seq, seq[1:])):
            continue
        if (grid*(base+val)).denominator == 1:
            expected.add(base+val)
    sol = a.transfer(O, grid)
    assert set(sol) == expected, (O, len(expected), len(sol))
    for r, witness in sol.items():
        assert witness.sites & a.J == ordinary
        assert a.endpoints <= witness.sites
        assert not misses(a.m, a.N, witness.sites)
        assert mass(witness.sites) == r == witness.total
        assert witness.full_ordinary == r + mass(O)
        assert witness.direct(r)
        assert witness.margin(r - F(3, 100), F(3, 100))
        assert not witness.margin(witness.full_ordinary, F(1, 100000))
    return len(expected)


def selection(a, table, target, contacts):
    H = lcm(*a.T, a.B)
    X = lambda i: "x"+str(i)
    def mask(row, bits):
        return "".join(str(int(n in bits)) for n in sorted(row))
    return dict(variables=list(map(X,sorted(a.T))),
                weights={X(n):H//n for n in sorted(a.T)},
                target=target*(H//a.B),
                relations=[dict(scope=list(map(X,sorted(row))),
                                allowed=[mask(row,bits) for bits in table[p]])
                           for p,row in a.rows.items()],
                coverage=[[X(n),X(n+1)] for n in contacts])


def classic(boundary=False):
    a = Transfer(16,103,(11,13,17,19))
    assert a.B == 2520 and len(a.T) == 25
    assert a.contacts == (33,38,51,65,76,77)
    table = legal_by_clearing(a)
    ref = reference(a,table)
    grid = lcm(a.B,*a.J)
    risks = {}
    choices = []
    for Y,val in ref:
        b = a.B*val
        assert b.denominator == 1
        risks.setdefault(int(b),[]).append(misses(a.m,a.N,a.J | Y))
        if b == 851:
            choices.append(sorted(Y))
    if boundary:
        return dict(reject=selection(a,table,851,a.contacts),
                    accept=selection(a,table,440,a.contacts),
                    relaxed=selection(a,table,851,()),
                    alternatives=choices,
                    positive=sorted(a.transfer([],grid)[a.full+F(440,a.B)].sites & a.T))
    accepted = {b for b in risks if frozenset() in risks[b]}
    only_varying = [b for b,z in risks.items()
                    if b not in accepted and not frozenset.intersection(*z)]
    assert (len(ref),len(risks),len(accepted),len(only_varying)) == (1872,318,104,119)
    assert 440 in accepted and 851 in only_varying and max(accepted)>851
    assert len(risks[851]) == 7
    critical = frozenset((38,65,76,77))
    assert all(C & critical for C in risks[851])
    assert all({i} in risks[851] for i in critical)
    assert compare(a, ref, grid, []) == 104
    print("16..103. Masks",len(ref),"mass values",len(risks),
          "covered",len(accepted),"uncovered with no fixed missed pair",len(only_varying))
    print("At 851/2520, missed-pair starts for seven masks",sorted(sorted(x) for x in risks[851]))
    print("At 440/2520, one cover adds",sorted(a.transfer([],grid)[a.full+F(440,a.B)].sites & a.T))
    assert compare(a,ref,a.B,[]) == 0
    assert not a.transfer([16],grid) and not a.transfer([17,18],grid)
    # An ordinary omission between two row sites demands both neighbors.
    assert {55, 57}.isdisjoint(a.J) and 56 in a.J
    count = 0
    for O in [*subsets([18,20,32,37,40,56,64,75,79,84,101], 2),
              frozenset((23,)),frozenset((67,))]:
        count += compare(a,ref,grid,O)
    print("69 ordinary patterns, sum of supported counts",count)


def six():
    a = Transfer(50,172,(17,19,23,47,59))
    grid = lcm(a.B,*a.J)
    ref = reference(a, legal_by_clearing(a))
    assert compare(a,ref,grid,[]) == 0
    holes = [misses(a.m,a.N,a.J | Y) for Y,_ in ref]
    assert a.contacts == (68,94,114,118,152,170)
    assert all({c} in holes for c in a.contacts)
    print("50..172. Joint rejection, each of the six single relaxations works")


def sweep():
    cases = positive = empty = pairs = 0
    for N in range(9,29):
        for A in range(2,6):
            if A*A >= N:
                continue
            for m in (2, (N+2)//3, N-5):
                a = Transfer.all_short(m,N,A)
                grid = lcm(a.B,*a.J)
                ref = reference(a,legal_by_clearing(a))
                for O in subsets(a.J,2):
                    n = compare(a,ref,grid,O)
                    cases += 1
                    pairs += n
                    positive += n>0
                    empty += n==0
    assert positive and empty
    print("Complete rows for all sampled spans. Trials",cases,"positive",positive,
          "empty",empty,"total attainable values",pairs)
    a=Transfer.all_short(2,12,3)
    assert not a.find(lcm(a.B,*a.J),len(a.J))
    assert mass((2,4,6,12)) == 1 and misses(2,12,{2,4,6,12})
    a=Transfer(2,8,())
    assert a.find(lcm(*a.I),0,a.full)[0]=="direct"
    assert a.find(lcm(*a.I),0,F(1),F(1,100))[0]=="repair prerequisite"
    assert not a.find(lcm(*a.I),0,F(1))
    print("Mechanical margin alone gives a false positive on 2..8 without the lift hypotheses")


if __name__ == "__main__":
    if sys.argv[1:] == ["json"]:
        print(json.dumps(classic(True)))
    else:
        classic()
        six()
        sweep()
