# A fixed criterion almost down to logarithmic row lengths

Use the notation and interval hypotheses of the exact criterion, now with the 17-digit multiplier and $L=\log N\ge10^{18},\ \ell=\log L$. Choose any real

```math
K=5\cdot10^{11}L\ell^6\le A_0\le L^{16},\qquad
       s=\log\left(\frac{A_0}{10^7 L\log(1280\ell)}\right),\qquad
       t=\lfloor L/(10^7\ell)\rfloor .
```

In particular $5\log\ell<s<15\ell$, since $\log(1280\ell)<\ell$.

**Theorem.** In the exact criterion one can instead take **all prime rows of length below $A_0$** and additional whole rows with fewer than

```math
N\exp(-ts/2)                                \tag{1}
```

sites. The collection is fixed before the endpoints and prescriptions. Existence with any prescribed bits on the ordinary prime rows below $A_0$ transfers in both directions between the test and an exact sum meeting **every adjacent pair**. In fact one can keep the supplied bits on **every retained prime row of length below $L^{16}$** through the final mass adjustment.

At $A_0=K$ the exceptional fraction is at most $\exp(-L\log\ell/(8\cdot10^6\ell))$. At $A_0=K L^\delta$ for any $0<\delta\le10$ it is also below $N^{-\delta/(4\cdot10^7)}$. These follow from $t\ge L/(2\cdot10^7\ell)$. Neither estimate counts the primary rows below $A_0$. In particular, for any fixed $\epsilon>0$ the main cutoff may be taken at most $L^{1+\epsilon}$ with a fixed power saving on the rest, once $N$ is large enough in terms of $\epsilon$.

The proof replaces part of the previously retained primary system. We never assert that the primary system alone decides the problem. The remaining rows can matter regardless of their number.

## Larger rectangles on these rows

Partition $A_0\le k=N/p<L^{16}$ into ranges $u\le k<1.03u$, starting at $A_0$ and truncating the last one. Use a common rectangle of even cofactors for the whole range. Set

```math
V=1024\ell,\quad T=1.25V,\quad U=.26u/V,\quad R=1.2U .
```

Take $j=2rv$, with $r\in(U,R]$ and $v\in(V,T]$ prime. These products are distinct since $U>T$, and $.5k<j\le.78k$. The counts $m_1,m_2$ of the two types of prime satisfy

```math
m_1>.15U/(16\ell),\qquad m_2>.08V/\log T
```

by [the same explicit prime estimates](../defect/rows.md#dimensions), since $\ell<\log U<\log R<16\ell$. Write $M=m_1m_2$. Then

```math
M>.00019u/(\ell\log T)>512t,\qquad
      M/(128T^2)>L .
```

For the latter use $u\ge5\cdot10^{11}L\ell^6$ and $\log T<\ell$. Moreover

```math
(3m_1/4)\log U>\log(pR),\qquad
   (m_2/2)\log V>\log R
```

by $U\ge .26K/V$, $\log(pR)\le L+16\ell$, and $.04V\log V/\log T>16\ell$. Thus [the overlap and energy proof](../defect/rows.md#overlap) applies without any change to its argument. After any erasure of at most $M/32$ centers every residue is still a subset sum of the available cofactor inverses modulo $p$.

There is room for further losses. The same argument permits erasing **$3M/64$** cells, leaving at least $M/64$ nonquiet cells in each nonzero frequency test. Indeed $M/(256T^2)>L$ still holds by the same numerical substitution.

## Contact with any row of length below $L^{16}$

Apply the block estimate to this common set of $M$ indices with $B_0=N/u$, separately for the two signs. If $pj+\sigma$ belongs to a prime row of length below $L^{16}$, it has **no** prime divisor in $(L^{40},L^{40000}]$. Indeed its large prime is above $N/L^{16}>L^{40000}$, and the cofactor is below $L^{16}$.

Retain the row if for either sign more than $M/64$ sites lack such a marker. The block size in the estimate satisfies

```math
m=\lfloor M/(256t)\rfloor\ge M/(512t)>3u/(L\log T),
 \qquad          2.8\cdot10^7/m\le e^{-s}.
```

The resulting retained weight in this range is at most $56B_0 e^{-ts}\cdot1.03u<58N e^{-ts}$. Summing over fewer than $600\ell$ ranges gives a bound $35000\ell N e^{-ts}$. On each row left over, erase from the pool all contacts with positions on any prime row of length below $L^{16}$. At most $M/32$ centers are lost.

## The pre-existing exceptions

The first construction retained at most $N^{.942}$ further sites, including the proper powers. Whenever more than $M/64$ of the current centers on a row touch these sites, retain that entire row too. A site can spoil at most two centers and each newly retained row weighs at most $L^{16}$, so this costs at most $128L^{16} N^{.942}$ in total. Include the pre-existing exceptions. We have

```math
35000\ell N e^{-ts}+(1+128L^{16})N^{.942}<N e^{-ts/2}.
```

For example $ts\le15L/10^7$, $ts/2>\log(70000\ell)$ at the onset and thereafter by $s>5\log\ell$, and $16\ell+\log(258)<.001L$.

On every remaining row erase the centers that touch the pre-existing exceptions. The total erasure is at most $3M/64$. Start from a legal covering assignment on the new retained collection, fill the rest of the prime rows of length below $L^{16}$, and correct these newly filled rows by deleting a suitable subset of each surviving pool. The deletions are interior, even and avoid every retained row. This gives a legal covering assignment on **the entire old collection**, with the required endpoint bits. Apply the exact test with prescribed short bits proved there. This proves sufficiency. Necessity is simply restriction.

In particular the proof adds no missed pairs. It has no method to produce the initial assignment on the retained collection or to rule one out in all cases. All logarithms are natural. The full result is a paper argument.
