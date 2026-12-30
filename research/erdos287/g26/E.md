# E · How much can a weighted diagonal lose at the primes?

**Paper theorem, with a Lean verification of the quantitative implication.** For the comparison functional below, a lower bound obtained by selecting a weighted diagonal puts a ceiling on the precision of all strictly cheaper approximations measured against that bound. Even many primes together cannot pay for the real size of the input by this route. The statement applies to any finite rational array with the specified certificate. It assumes neither the G23 projection nor a solution to Erdős 287.

## The precise comparison

Use natural logs. A placed tensor here is a finite multidimensional array, each index at its own one of finitely many distinct points. A point map is a linear map on the index space at that point. Let $w>0$ be the width of the points. Use **one fixed** geometric price H with the following property. For each prime p and **every** $t>0$ a local price $P_{p,t}$ exists and satisfies $P_{p,t}(X)\le H(X)$ for every locally integral rational X. Use the local direct-sum and point-map laws with scalar weight $t\log|x|_p$ and $|p|_p=p^{-1}$. These are the hypotheses supplied in [Eto v1, Definition 5.12, Lemma 5.14 and Theorem 5.15](https://arxiv.org/html/2612.39031v1). The upper comparison suffices, even without invoking the product inequality. They are explicit external inputs. See also the [pinned sample definition](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/ProductFormula.lean#L439-L468) for the order of quantifiers. We do not infer these properties from a bare height inequality or a different functional.

Let $T\ne0$ be integral. Suppose a coordinate restriction gives a diagonal of size $r\ge2$ with nonzero integer entries $a_i$. This means only the entries with all indices equal survive. Its global price is $G=w\log r$, since one leg can scale the coefficients to 1 over the rationals. At a finite set of primes, for n copies, suppose rational arrays $Z_p$ of the same format satisfy
$$
 \|T^{\otimes n}-Z_p\|_p\le p^{-b_p}, \quad H(Z_p)\le n(G-\delta),
 \qquad n\ge1,\quad b_p\in\mathbb N,\quad \delta>0.
$$
The local norm is the maximum absolute value of the entries. The zero tensor has price minus infinity. Then
$$
\boxed{(1-e^{-n\delta/w})\frac{\sum_p b_p\log p}{n}
   \le \frac1r\sum_i\log |a_i|
   \le \log\|T\|_2-\tfrac12\log r.}                                      \tag{1}
$$
In particular a unit diagonal forbids even one positive digit of precision at a single prime below this price. If the target is the *actual* $H(T)>G$, some savings above G may remain. This is the key scope restriction.

## Proof

**Local persistence.** Fix a finite format and a locally integral block X equal to a diagonal of ones of size k modulo p. For $k>0$, its difference from the diagonal has at most C nonzero entries, with C the box size. By the direct sum law the local price of the diagonal is $w\log k$. By the sum bound on the error entries, or by Lemma 5.14(f),
$$
 k\le \exp(P_{p,t}(X)/w)+ C\exp(-t\log(p)/w)
    \le \exp(H(X)/w)+ C\exp(-t\log(p)/w).
$$
Taking t arbitrarily large gives $k\le\exp(H(X)/w)$. The local price can change with t. The tensor X and H are fixed. Take this limit **before** varying n. The same argument works with k replaced by $\exp(P_{p,t}(Y)/w)$ if the latter is constant in t, as for the colliding blocks in [A](A.md).

**Word selection.** Set $v_p(i)=\operatorname{ord}_p(a_i)$. In the restricted n-fold diagonal retain only words $x=(x_1,\ldots,x_n)$ of cost $\sum_j v_p(x_j)<b_p$, on every leg. Let their number be $k_p$. Restrict $Z_p$ in the same way. Divide each retained row on one leg by its corresponding coefficient $\prod_j a_{x_j}$. The error in every entry of that row still has valuation at least 1. These maps can contain p in the denominator. We apply **global** monotonicity for the maps, then local domination to the resulting locally integral array. It is congruent to the unit diagonal. Thus $k_p\le r^n e^{-n\delta/w}$. If no word survives, this inequality is automatic.

**Counting.** Every excluded word costs at least $b_p$. The sum of costs over all words is $nr^{n-1}\sum_i v_p(i)$, by counting each letter at each position. Therefore
$$
 b_p(r^n-k_p)\le n r^{n-1}\sum_i v_p(i).
$$
Multiply by $\log p$, sum and divide by $nr^n$. Each nonzero integer $a_i$ has $\sum_p v_p(i)\log p\le\log |a_i|$ on any subset of primes. Finally use the arithmetic-geometric mean inequality on $|a_i|^2$ and $\sum_i |a_i|^2\le\|T\|_2^2$ for selected coordinates. This proves (1).

**Sharp local test.** For the diagonal alone, zero all words of cost at least $b_p$ and keep the others. This approximation has the requested precision and price $w\log k_p$ if nonzero. The preceding argument proves this minimum exactly for the diagonal. Nonconstant weights can genuinely lose structure. For example two labels of weights 1 and p retain only one at precision p. It is the total cost of such losses that matters.

## Consequences and limits

At fixed T and $\delta$, as powers increase the precision per copy has upper limit at most $\log\|T\|_2-\frac12\log r$. This leaves a strict deficit against the ordinary Euclidean height in the [finite-place height test](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Height/Spec.lean#L22-L33) for this type of certificate. Integer depths cause no problem for prescribed real rates on a fixed set of primes. Round the required precision down in base p and the loss per copy tends to zero. The theorem does not identify every price satisfying that test with H.

For the direct product comparison there is an even simpler bound against G. Coordinate selection is integral at each p. Hence
$$
 P_{p,t}(T)\ge w\log\sum_i |a_i|_p^{t/w}
 \ge G-(t/r)\sum_i v_p(i)\log p .
$$
The second inequality uses the arithmetic-geometric mean. Summing the maximum possible *positive* losses relative to G gives the same ceiling times t. This says nothing about losses relative to a larger independently proved global value.

**Narrowing after testing arbitrary extraction.** For a fixed integral point-map extraction the proof of (1) up to the first inequality is unchanged. The last upper bound may need the extra $\log K$, where K is the real Euclidean operator norm of the product of the maps. For example, merging h copies of each completion turns unit coefficients into h, with norm $\sqrt h$. The sum of squares increases from $rh$ to $rh^2$. Thus the unqualified coordinate estimate would be false for this map. One can still use it for contractions or a separate proven size bound. For rational maps clear their denominators before comparing and account for the scaling. Arbitrary power-dependent maps, other arithmetic comparisons, and methods with no such diagonal lower bound are outside this conclusion.

## Verification

[LocalBound](LocalBound.lean) proves the limiting scalar implication with the fixed constants and a potentially different witness at every parameter. [WordBound](WordBound.lean) proves the word count and weighted estimate. [Joined](Joined.lean) combines them, including zero surviving words, and proves the per-copy corollary with explicit valuation and mean-log bounds. [Kernel replay](join-check.txt) covers seven results via [the replay script](check.py). The tensor restriction, local price hypotheses, prime factorisation input and norm comparison in this application are paper steps. No external tensor library was imported. This theorem limits a proof method. It excludes no maximum by itself.
