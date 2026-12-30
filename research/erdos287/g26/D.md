# D · An exact detector and the cost of combining prime tests

**The full prime-power test is exact on the relevant covers. Reject the proposed additive reconstruction and ordinary cut-rank savings. Park other layouts.** There is a distinction between deciding whether one specified list has sum one and using that decision to rule out all such lists. We can do the first. The second has no net estimate from these constructions.

## The auxiliary table

Let $I=[m,M]$, $L=\operatorname{lcm}(1,\ldots,M)$, $A=\sum_{i\in I}1/i$. Write $W(S)=\sum_{s\in S}L/s$. Include every cover with both endpoints, keeping the selection variables:
$$
 F(z,\mathbf y)=\sum_S z^{W(S)}\prod_{s\in S}y_s.
$$
Starting with $(U,V)=(y_m z^{L/m},0)$, update $(U,V)\mapsto(y_i z^{L/i}(U+V),U)$ for each subsequent i and return U at M. The states distinguish selection and omission of the most recent site. This enforces the guards and endpoints without a mass test. The coefficient of $z^L$ retains each exact cover as a distinct monomial of coefficient one. Dropping the y variables could merge terms and introduce spurious cancellations in finite characteristic.

**Quotient control.** Each omitted b has a distinct selected predecessor $b-1$ with strictly larger reciprocal. Thus $AL/2<W(S)\le AL$, also for no omissions. If an exact cover exists then $1\le A<2$. Outside this window stop immediately. Within it all cover totals occupy an interval of length $AL/2<L$, so reduction modulo L is injective on the attained **totals**. In particular
$$
 [W=L]=\prod_{p^e\Vert L}[W\equiv0\bmod p^e].
$$
This uses the bound on the quotient as well as divisibility. The restrictions apply throughout both intervals of the older G24 analysis, with no minimum-width hypothesis.

## Stress test on the same interval

Suppose an exact cover exists. We have $m\le M/2$, since otherwise the list has at most m terms, each at most $1/m$ in reciprocal size and with strict inequality for M. Let $\mathcal P$ be the primes strictly between $M/2$ and M and put $k=|\mathcal P|$. Each is interior and absent, since it alone could contribute a nonzero residue to W modulo itself. For **every** subset J of these primes insert its members. The new selection is still an endpoint-preserving cover and
$$
 W_J=L+\sum_{p\in J} a_p,\qquad a_p=L/p.
$$
Each insertion changes exactly one of the full prime-power residues and changes it by a unit there. Thus there are $2^k$ distinct totals, with the target only at the empty subset. All lower bounds below concern this conditional family. They make no assumption about the independence of choices *within* the set of exact covers. They are substantive when k is large.

### Evaluations and repeated probes

Evaluations at roots of unity whose orders divide L and omit a prime p of the family cannot distinguish insertion of p in the exponent. For any finite sum of functions on the cube, if each summand ignores even one choice (possibly different choices for different summands), its mixed difference
$$
 \mathcal D f=\sum_{J\subseteq\mathcal P}(-1)^{|J|} f(J)
$$
vanishes by pairing. The unit target indicator has difference one. This works over every nontrivial commutative ring, including characteristic two. The [Lean proof](Toggle.lean) and [kernel replay](toggle-check.txt) check this statement on a whole Boolean cube. The construction of the cube here is on paper. This conclusion concerns the **exponent filter applied to each monomial**. A function that also interrogates all the selection bits need not ignore any choice.

There are two stronger cost tests for this first construction.

* **Rational polynomial in W.** An exact polynomial f with $f(W_J)=[J=\varnothing]$ has degree at least $2^k-1$ by distinct roots. If B is a positive common denominator of its coefficients in the ordinary monomial basis, then
$$
 \prod_{p\in\mathcal P} a_p\mid B,\qquad
 \log B\ge k\log L-\sum_{p\in\mathcal P}\log p .
$$
  For an integral polynomial g the difference $g(x)-g(x+a)$ belongs to $a\mathbb Z[x]$. Apply these differences for every step $a_p$ to $Bf$ and evaluate at L. The result is B. This is a denominator bound for that basis and detector, independent of how it is evaluated.
* **Local Taylor coefficients at 1.** In characteristic $\ell$ prime, repeated evaluation via the coefficients of $z^W$ at $z=1+x$ gives the mixed difference
$$
  (1+x)^L\prod_{p\in\mathcal P}\big(1-(1+x)^{a_p}\big).
$$
  Its first nonzero degree is exactly $J_\ell=\sum_{p\in\mathcal P}\ell^{v_\ell(a_p)}$. For $a_p=\ell^v u$ with $\ell\nmid u$, Frobenius gives $(1+x)^{a_p}=(1+x^{\ell^v})^u$ and the first changed coefficient is u. Orders add in the product. No linear combination of probes of order below $J_\ell$ can recover the target at that prime. This includes Hasse derivatives and avoids any division by factorials. Taking the $\ell$-th power of F alone multiplies every exponent, including all mask exponents, by $\ell$ and gives no exact projection.

The bounds do not cover arbitrary nonlinear combinations, arbitrary evaluation points, or all polynomial bases.

## The one redesign using digits and carries

For each prime power $p^e\Vert L$, add the three integer partial sums of [C](C.md) digit by digit in base p. At position j start with carry $c_j$, add the three digits there to obtain v, emit $v\bmod p$, and set $c_{j+1}=\lfloor v/p\rfloor$. Start $c_0=0$. Induction modulo $p^{j+1}$ gives the low digits of W, with $0\le c_j\le2$. All first e digits must vanish. The product over primes is exact by quotient control. This product escapes the additive obstruction because it couples the choices. Using full residue tuples instead of total labels only renames the columns on the attained totals.

**Cut-rank check.** Give the unfiltered table one binary index per site and one total index. Across any interior cut, group the prefix x as rows and the suffix y together with the total w as columns. For the exact slice, fix $w=L$. Drop rows or columns failing an internal edge or endpoint test. Write a and b for the cleared masses of x and y. There is a block for each equality $a=w-b$. Within a block only the adjacency condition across the cut remains. According to the last prefix bit and the first suffix bit every block is obtained by duplicating or deleting rows and columns of
$$
 \begin{pmatrix}0&1\\1&1\end{pmatrix}.
$$
Thus each nonzero block has rank one or two with a full-rank minor of determinant $\pm1$. The product of those minors is a unit minor of full rank for the table. This works with full totals, the exact slice, and the equivalent full residue encoding on the stated window. At the mask versus total cut, the unfiltered rank is the number of distinct totals, at least $2^k$ under the assumption above. Selecting one mask per total gives an identity.

Every such rank survives reduction at **every** prime. Tensor powers retain a unit minor of the powered rank. Even a rational matrix congruent to that power modulo p has at least that rank. Therefore an opposing rank bound below this one cannot be attained at positive precision at any prime. This also covers a two-site placement where the price is distance times log rank. A large rank of the unfiltered table gives no such lower bound for the extracted slice. The proof gives no upper bound for a different many-site functional.

**Decision.** Exact reconstruction is possible. Neither the additive probes nor the cut ranks provide the required arithmetic advantage, and no estimate paying for joint reconstruction in another layout was established. Reopen with a genuinely joint estimator, its error bound and a comparison surviving powers after recovery. [Finite controls](Controls.md) and [independent stress checks](stress.py) cover the digit and rank arithmetic. The synthetic totals used to check probe orders do not come from any alleged counterexample.
