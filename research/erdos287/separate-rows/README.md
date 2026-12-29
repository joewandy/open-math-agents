# Distant rows of multiples can force matching choices

[Overview](../README.md) · [Proof](Proof.md) · [How large the examples get](Scale.md) · [Exact example](Control.md)

Suppose the largest denominator is $M=Kq$ with $K,q$ prime. The list uses cofactor $K$ in the row of multiples of $q$. A larger prime $p$ cannot use that cofactor because $Kp>M$. Can we force the two rows to agree on this choice?

**Sometimes.** Let $D$ clear $1,\ldots,K$, let $C=\sum_{j=1}^K D/j$, and let $G$ be a product of distinct primes between $K/2$ and $K$, with the upper endpoint allowed. Assume $p>q>\max(K,G)$, $K\nmid D/K$, $p\equiv q\bmod G$ and $\lfloor C/q\rfloor^3<G$. If both rows were occupied, their positive cleared sums divided by their respective primes would have to agree. Reducing modulo $K$ would force the same choice of cofactor $K$. Thus **no multiple of $p$ can occur**. [Sites](../lean/Sites.lean) proves this from the exact identity.

## Three levels of evidence

| Result | Status |
|---|---|
| [Signed comparison](Proof.md) for more general relations | Lean proves the implication and a sufficient size bound for finding a short relation. A relation can be compatible with both rows. |
| [Existence of excluded endpoint pairs](Scale.md) for every prime $K\ge18013$ | Paper argument with an independent numerical check at 18013. The examples restrict pairs of endpoints. No new interval of maxima follows. |
| [354 distinct denominators](../evidence/g25/list.txt) summing reciprocally to one | The integer and rational [audits](../evidence/g25/audit.txt) agree. Both neighbours of both blocking primes occur. The list extends below the test interval and has large gaps. |

In the [exact example](Control.md), the extra prime has **47 multiples**. Its row forces a hole next to another compulsory omission. [Concrete](../lean/Concrete.lean) excludes every counterexample at that maximum, which is already in the finite prefix. An arbitrary list may have a different extra constraint. We have no argument guaranteeing one at every maximum.

Run `python3 reproduction/evidence.py` from the project root to reproduce the search, construction and checks. For the Lean part use target `separate` in the [reproduction instructions](../reproduction/README.md).
