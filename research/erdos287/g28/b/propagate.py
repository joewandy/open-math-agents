"""Moving the upper bound on the minimum, with two exact finite algorithms.

The model retains only the named top rows, endpoint selection, both span
bounds, and contact edges. Free sites can all be selected. It does not
infer unit mass from the residue masks.
"""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json, sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1] / 'support'))
from math287 import PrimeRow, Word
from math287.rows import small_prime

class Instance:
    def __init__(self,M,labels,edges=None):
        word=Word(2,M)
        self.M=M
        self.upper=(10*M+26)//27
        self.lower=13533*M//100000+1
        self.labels=tuple(labels)
        self.owner={}
        self.dom=[]
        for i,(p,e) in enumerate(self.labels):
            q=p**e
            assert q<=M<p*q and q*q>M
            row=PrimeRow(word,p,e)
            self.dom.append(tuple(row.masks()))
            for n in row.sites:
                assert n not in self.owner
                self.owner[n]=i
        all_edges={n for n in self.owner if n+1 in self.owner}
        self.edges=sorted(all_edges if edges is None else edges)
        assert set(self.edges)<=all_edges
        self.limit=self.M
        def floor(i,demand):
            return max((min(A,default=M) for A in self.dom[i] if A>=demand),default=0)
        self.floor=lru_cache(maxsize=None)(floor)

    def round(self,u):
        """Orient each required contact once. Return the best possible start."""
        bounds=[self.M]*len(self.dom)
        D=[frozenset() for _ in bounds]
        if self.M in self.owner:
            i=self.owner[self.M]
            D[i]=frozenset([self.M])
            bounds[i]=self.floor(i,D[i])
        active=[x for x in self.edges if x>=u]
        best=0
        def branch():
            nonlocal best
            top=min([u]+bounds)
            if top<=max(best,1):
                return
            # Already served contacts need no further demand.
            split=None
            for a in active:
                if a in D[self.owner[a]] or a+1 in D[self.owner[a+1]]: continue
                choices=[]
                for v in (a,a+1):
                    i=self.owner[v]
                    nxt=D[i]|{v}
                    b=self.floor(i,nxt)
                    if b>max(best,1):
                        choices.append((i,nxt,b))
                if not choices: return
                if split is None or len(choices)<len(split):
                    split=choices
                    if len(split)==1: break
            if split is None:
                # The actual first denominator, if owned, must itself occur.
                while top>max(best,1):
                    if top not in self.owner:
                        best=top
                        return
                    j=self.owner[top]
                    if self.floor(j,D[j]|{top})>=top:
                        best=top
                        return
                    top-=1
                return
            for i,nxt,b in split:
                prev,old=D[i],bounds[i]
                D[i],bounds[i]=nxt,b
                branch()
                D[i],bounds[i]=prev,old
        branch()
        return best

    def oracle(self,m,at=None,separate=False):
        """Fix the start first. Eliminate entire masks, without orienting edges."""
        at=m if at is None else at
        domains=[]
        for i,d in enumerate(self.dom):
            need={x for x in (m,self.M) if self.owner.get(x)==i}
            d=[A for A in d if A>=need and (not A or min(A)>=m)]
            if not d: return False
            domains.append(d)
        pending=[a for a in self.edges if a>=at]
        if separate:
            possible=set().union(*(A for d in domains for A in d))
            return all(a in possible or a+1 in possible for a in pending)
        def fit(left,rows):
            if not left: return True
            i=min({self.owner[v] for a in left for v in (a,a+1)} & rows,
                  key=lambda i:(len(domains[i]),i))
            rest=rows-{i}
            for A in domains[i]:
                rem=[a for a in left if a not in A and a+1 not in A]
                if all(self.owner[a] in rest or self.owner[a+1] in rest for a in rem):
                    if fit(rem,rest): return True
            return False
        return fit(pending,set(range(len(domains))))

    def solve(self):
        path=[self.upper]
        while path[-1]>=self.lower:
            u=path[-1]
            best=self.round(u)
            # The direct oracle checks the entire relaxed round including
            # any sub-threshold drop and a start on a retained row.
            assert best==next((m for m in range(u,1,-1) if self.oracle(m,u)),0)
            if u==best: break
            path.append(best)
        valid=range(self.upper,self.lower-1,-1)
        static=next((m for m in valid if self.oracle(m)),0)
        individual=next((m for m in valid if self.oracle(m,separate=True)),0)
        assert static==(path[-1] if path[-1]>=self.lower else 0)
        assert individual>=static
        return dict(M=self.M,rows=[p**e for p,e in self.labels],edges=self.edges,
                    lower=self.lower,path=path,static=static,separate=individual)

def main():
    assert __debug__
    tests=[(18,[(3,2),(7,1),(13,1)],None),
           (172,[(p,1) for p in (17,19,23,47,59)],None),
           (610,[(p,1) for p in (281,47,53,239)],[281,423,477]),
           (1071,[(p,1) for p in (89,107,1069)],[534,1068,1069])]
    for N,d,e in tests:
        T=Instance(N,d,e)
        ans=T.solve()
        if N==172:
            assert T.oracle(50,separate=True) and not T.oracle(50)
        if N==610:
            assert T.oracle(189,separate=True) and not T.oracle(189)
        print(json.dumps(ans,sort_keys=True))
    counts=Counter()
    first={}
    digest=sha256()
    for N in range(48,257):
        labels=[(p,1) for p in range(isqrt(N)+1,N//4+1) if small_prime(p) and N//p<=13]
        ans=Instance(N,labels).solve()
        digest.update((json.dumps(ans,sort_keys=True)+'\n').encode())
        kind=('fixed' if ans['static'] else 'reject',min(len(ans['path'])-1,2))
        counts[kind]+=1
        first.setdefault(kind,ans)
    assert sum(counts.values())==209
    print('Sweep N=48..256, 4 to 13 sites on ordinary rows above the square root')
    print(digest.hexdigest())
    for k in sorted(counts):
        print(*k,counts[k],json.dumps(first[k],sort_keys=True))

if __name__=='__main__': main()
