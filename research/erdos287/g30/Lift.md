# From most residues at most primes to every residue at every large prime

This is the outcome of checking the second independent proposal. A threshold for a single prime cannot give the missing **placement** of its neighbour. It can give a rigorous obstruction to using the wrong prime, including when several sites are fixed at once. The distinction between almost all primes and **every** prime is important.

## Whole initial intervals

Write $s(k)$ for the natural logarithm of the number of distinct rational subset sums of $1,1/2,\ldots,1/k$. Put $b(x)=\min\{k:s(k)\ge\log x\}$. For a prime $p$, write $f(p)$ for the least height giving **every** residue modulo $p$ by reciprocal subset sums. All denominators used below are strictly smaller than the modulus when reducing at $p$.

**Written theorem.** For every fixed $\epsilon>0$ and every sufficiently large prime $p$, each residue has a representation using distinct denominators at most

```math
(1+\epsilon)\log p\, b(\log p)                         \tag{1}
```

with real reciprocal sum in $[1/4,1/2]$. This includes a nonempty representation of zero. The principal inputs are [Pengcheng Chen, Recursive Entropy, Theorems 1.1–1.2](https://hexagonmath.org/pdf/2611.01291v1#page=3) and [the same author's rational-grid Theorem 1.4](https://hexagonmath.org/pdf/2611.01225v1#page=2). This version does not require the stronger internal G23 or G28 results.

By Chen's entropy estimates $b(x)=o(\log x\log\log x)$. For example in (4) there, $s(j)\gg j/\log j$ by the distinct choices on primes in $(j/2,j]$, so the sum in parentheses tends to infinity. Apply this at any fixed positive multiple of $\log x\log\log x$. Thus (1) is $o(\log p\log_2 p\log_3 p)$, where $\log_j$ denotes $j$ iterations. Compare [Chen's Theorem 1.3](https://hexagonmath.org/pdf/2611.01225v1#page=2), with the twelfth power of $\log_3 p$ and the same real-sum constraint, and [Allen's elementary construction, Lemma 5](https://hexagonmath.org/pdf/2612.10135v1#page=4). The comparison is with these statements. We make no general priority claim. The elementary counting lower bound $f(p)\ge b(p)$ still differs from (1).

## A sieve on the target numerator

We use the following elementary fact. Suppose $\mathcal R$ contains $O(x/\log x)$ primes in $[\delta x,x]$, with $\delta>0$ fixed. At each prime forbid a proportion $\rho_r=o(1)$ of the residues, uniformly. In **any** arithmetic progression of length at least $\exp(c x)$, with $c>0$ fixed and step coprime to all these primes, at least one term avoids every forbidden set, for all sufficiently large $x$.

To see this, write $n$ for the length, $a=|\mathcal R|$ and $u=\sum_r\rho_r=o(x/\log x)$. Use the odd truncation of inclusion–exclusion at an odd $j\sim cx/(4\log x)$, using the full sum if $j\ge a$. For each choice of $i$ primes the count satisfying all $i$ forbidden conditions differs from $n\prod\rho_r$ by at most $x^i$ by the Chinese remainder theorem and progression counting. Total rounding error is at most $2^a x^j\le e^{cx/2}$. The main product $\prod(1-\rho_r)\ge e^{-2u}$. The omitted absolute tail in units of $n$ is at most $\sum_{i>j}u^i/i!$, bounded by $2(eu/(j+1))^{j+1}=o(e^{-2u})$ since $u=o(j)$, with a zero tail if $u=0$. The odd truncation is a lower bound, proving the fact. This works with highly nonuniform forbidden sets. No independence of the actual residues along the short progression is assumed.

## The lift

Fix small $0<\delta<1/10$, to be chosen in terms of $\epsilon$, and put

```math
x=(1+4\delta)\log p,\qquad k=\lceil(1+\delta)b(x)\rceil .
```

Use the primes $r\in[\delta x,x]$ for which reciprocal sums through $k$ cover all but $o(r)$ residues. By Chen's Theorem 1.2 at factor $1+\delta$, the omitted primes are $o(x/\log x)$. Cover the interval by a fixed number of dyadic ranges with left endpoint $P\le x$ and use $b(P)\le b(x)$. Only **near** coverage by ordinary subsets is needed. Let $R$ be the product of the retained primes and $C=\operatorname{lcm}(1,\ldots,k)$. The prime number theorem gives $\log R=(1-\delta+o(1))x$, so $\log(R/p)>c_\delta x$ for a fixed positive $c_\delta$ eventually. Also $k=O(\log x\log\log x)<\delta x$.

For a prescribed residue $v\bmod p$, seek an integer $n$ with

```math
.35 CR\le n\le .45 CR,\qquad n\equiv v CR\bmod p .
```

This progression has exponential length in $x$. For each $r\mid R$ require

```math
n\equiv C(R/r)\sum_{j\in J_r}1/j\pmod r,\qquad
                    J_r\subseteq[1,k].                          \tag{2}
```

The coefficient is a unit modulo $r$, so the unavailable numerators occupy proportion $o(1)$. The preceding sieve supplies one $n$. Choose a realizing subset in **each** row at this common numerator and use the denominators $rj$ for $j\in J_r$. They are distinct because $j<\delta x$ and all the $r$'s are at least $\delta x$.

Their total real mass $B$ is $O_\delta((1+\log k)/\log x)=o(1)$, even using every possible entry. Now $n-CRB$ is integral and is divisible by every $r\mid R$ by (2). Hence the residual $n/(CR)-B$ is on the grid $C^{-1}\mathbb Z$ in $[1/4,1/2]$. Chen's Theorem 1.4 represents it exactly with distinct denominators $O(k\log k(\log\log k)^{12})=o(x)$. They are below every $r$, so the union is disjoint. The resulting sum is exactly $n/(CR)$, with residue $v\bmod p$. The height is at most $xk$. Monotonicity and $b(P^t)\sim t b(P)$ for fixed $t>0$ imply $b(x)\sim b(\log p)$ by squeezing. Taking $\delta$ sufficiently small proves (1). This proof uses only a fixed margin in the exponent of $R/p$. It gives no numerical onset.

## A tail with arbitrary protected decisions

The following strengthening uses the [G23 moving-window theorem](../g23/threshold/README.md#statement) and [small grid reserve](../g23/defect/reserve.md), both paper inputs. For $0\le\alpha\le.37$ define

```math
c_\alpha(y)=\log\#\{\text{rational reciprocal subset sums on }(\alpha y,y]\},\qquad
 I_\alpha(s)=\int_1^s c_\alpha(y)y^{-2}\,dy,\qquad
 B_\alpha(x)=\frac{\log x\log\log x}{I_\alpha(\log\log x)} .
```

Fix $\alpha$. For each fixed $\epsilon>0$, put

```math
H_p=\lceil(1+\epsilon)\log p\,B_\alpha(\log p)\rceil .
```

For **all** sufficiently large primes $p$, all integer $H_p\le N\le2H_p$ and any at most $\lfloor\sqrt N/(\log N)^6\rfloor$ forced membership decisions on $(\alpha N,N]$, the remaining choices can realize **any** target residue modulo $p$ in total. When $\alpha>0$ the total mass can be kept in $[1/4,1/2]$. At $\alpha=0$ that mass guarantee holds for deletions but arbitrary forced inclusions can cost more than the allowed mass.

Here are the modifications to the proof. Use the same $x$, making $\delta$ small enough that $N/x\ge(1+\delta)B_\alpha(x)$. Indeed $0\le c_\alpha(y)\le y\log2$, $I_\alpha(s)$ is bounded below by a positive constant for large $s$, and changing $\log p$ to $x$ changes the argument of $I_\alpha$ by $o(1)$. Thus $B_\alpha(x)\sim B_\alpha(\log p)$. For each $r$ use $\alpha N/r<j\le N/r$, where $N/r=O_\delta(\log x\log\log x)\le(\log x)^2$. The near-coverage assertion of G23 applies uniformly to these windows, outside $o(x/\log x)$ primes. Remove also any row containing a protected site. Each site rules out at most one row since $(\delta x)^2>N$, so at most $\sqrt N=o(x/\log x)$ more primes are lost. The estimate on $R$ survives. Subtract all forced ones from the target residue first, and exclude all protected sites from all free choices.

Use $C=\operatorname{lcm}(1,\ldots,\lfloor\sqrt N\rfloor)$, which includes every eligible cofactor and no $r$. Demand $.26\le n/(CR)\le .27$. As before the residual after the large rows is a grid value, now in $[.25,.27]$. We verify that the grid alone can supply it on the required tail.

* Divisors of $C$ in $(.37 N,N]$ have mass $(1-\log2)\log(1/.37)+o(1)>.30$. To check this, sites carrying a proper power above $\sqrt N$ cost $o(1)$ by the count in [G28](../g28/d/Return.md#3-one-path-to-exact-mass). Other excluded sites have a unique prime $q>\sqrt N$. Summing over those primes gives $\log(1/.37)\sum_{\sqrt N<q\le N}1/q+O(\pi(N)/N)$, by harmonic interval summation with error $O(q/N)$ before dividing by $q$. The prime sum tends to $\log 2$. Deleting the protected sites costs $o(1)$.
* The reserve $C_1\subset(.5N,.83N]$ can still be chosen avoiding those sites. In [the original block proof](../g23/defect/reserve.md#construction) there are $\gg\sqrt N/(\log N)^3$ candidate blocks per highest power $q$. Indeed the two auxiliary primes are chosen in $(Z_q,1.05Z_q]$ with $Z_q^2=N/(128 q\log N)\ge\sqrt N/(128\log N)$. The prime number theorem gives $\gg Z_q/\log N$ choices for each. Each forbidden site deletes at most $(\log N)^2$ blocks there, costing at most $\sqrt N/(\log N)^4$ altogether and leaving enough for $\lceil N^{.4}\rceil$ intact blocks. The Fourier argument uses just the intact blocks and its original multiplicity bound, as in [G28's protected version](../g28/d/Return.md#a-small-grid-reserve-avoiding-all-prescribed-sites). Write $w$ for the reserve mass. It tends to zero and is at least $N^{-.12}$.
* Accumulate available grid sites **outside** the reserve one by one until the residual is first at most $2w/3$. There is enough mass and the jump is at most $1/(.37N)<w/3$. The remaining grid value lies in $[w/3,2w/3]$ and is supplied exactly from the reserve. No grid site intersects a chosen $r$-row. For $\alpha>0$ forced ones have mass at most $\sqrt N/(\alpha N)=o(1)$.

This proves the assertion, including the simultaneous nature of the protected decisions. In particular any given site in the row can be required while cancelling its contribution. The construction returns an actual **row mask**. It cannot be used to substitute that mask into a pre-existing exact list without a further return argument.

## Consequence for spacing and for actual maxima

Take $\alpha=.37$. For a top power $t=p^e\le M<pt$ put $K=\lfloor M/t\rfloor$. If $K\ge H_p$, put

```math
b_K=\left\lfloor\frac{\sqrt K}{(\log K)^8}\right\rfloor .
```

We claim that **any** decisions on at most $b_K$ of the eligible sites in this row extend to a mask passing its congruence. Put $D=K/H_p$. Choose an integer $d\in[D/2,D]$ with $d\ge1$, to be specified below, and $N=\lfloor K/d\rfloor$. Thus $H_p\le N\le2H_p$. Use the preceding result on cofactors $dj$ for $.37N<j\le N$. They are above $.37(K-d)>.369K$ eventually, and $d$ is a unit modulo $p$. Any interval of full harmonic mass at least one starts at $A\le1+M/\exp(1)$, hence $A/t\le1+(K+1)/\exp(1)<.369K$. The entire correcting set is available.

If $D$ is bounded by a fixed constant, choose $d=\lfloor D\rfloor$. Then $b_K\le\sqrt N/(\log N)^6$ for all sufficiently large $p$. If $D$ exceeds a sufficiently large absolute constant, use the $\gg D/\log D$ primes in $[D/2,D]$. Any cofactor through $K$ is divisible by at most $\log K/\log(D/2)$ of them. Some choice of $d$ thus encounters only

```math
O(b_K\log K/D)=O\left(\frac{\sqrt{H_p}}{\sqrt D\,(\log K)^7}\right)
                       < \sqrt N/(\log N)^6
```

prescribed sites. Fix all requested decisions outside this scaled set and take every other exterior bit zero. Inside it apply the tail result with its own prescriptions to cancel the exterior residue, multiplying the target by $d$ before dilation. This proves the claim. In particular no single site can be forced absent by this top test, even after fewer than $b_K$ other prescribed decisions. The [panel consequence](Panel.md) uses all those demands at once.

For an actual maximum $M=Kp^e$ with $H_p\le K<p$, prescribe $K$ selected. The resulting top cancellation uses only cofactors above $.369K$. At each lower power still above $\lfloor\sqrt M\rfloor$ with integral cofactor limit $k'\ge2p$, the next digit can be cancelled by at most one unit in $[k'-p,k')$, hence at least $k'/2$. Skip a zero target. This is [the G28 descent](../g28/Optimal.md#2-computing-the-part-of-the-endpoint-bound-relevant-to-coverage). The seed is now on the square-root grid. The G28 completion proves existence of a genuine exact list with maximum $M$ and start at least $.36M$. This last conclusion is existential, with no coverage guarantee. It does not assert that every complete choice of short-row masks transfers automatically.

## Why we stopped the original single-row variant

The proposal's lower test at $c\log p\log_2 p/\log_3 p$ for $c<1/\log 2$ on almost all primes is covered by the G23 lower threshold. Its upper construction by repeated extensions is an independent way of covering a whole row. The lifting step above goes further by using typical **auxiliary** primes to control a prescribed outer prime and a single numerator. We retain the original mechanism and bounded controls, including the 18-site case. The proposed count of sparse adjacent starts gives a short **additive** hole. A multiplicative chain can jump over it, so we do not rely on that count or pursue longer searches. The new limitation does not replace the need to control the positions of the shorter rows or their interactions.
