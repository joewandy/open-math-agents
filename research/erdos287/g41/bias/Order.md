# Three and four labels in the conditional comparison

**A sharp distinction in a specified class of models.** Freeze the original eligibility pattern as in [Comparison](Comparison.md), leave every ineligible value in place and give each eligible index its own conditional integer law $p_i W_i$. Say that a replacement law agrees through order $d$ if, for every original argument, the joint law of any at most $d$ eligible indices in one group is their product law. There is no restriction on larger sets of indices. Under the [mask estimates](Mask.md) and [one-label transfer](Marginal.md) we obtain the following results.

* Agreement through order four suffices for $\Theta<.041847$.
* A law agreeing through order three can give $\Theta>.05071$.

The second example is separate from the example matching arbitrary products of short divisor tests. No simultaneous realization of the two examples is claimed. The actual shifted integers have no established agreement hypothesis. Their values at a fixed original argument are deterministic.

Use the original $t,m,\mu,\mathcal E$ and the group intensity $\lambda=\sum p_i$ over eligible indices. We use the stronger forms in (1) and (5) of Mask,
\[
 .99999\le m\le1.00001,\quad
 \mathcal E\lambda=t,\quad \mathcal E(\lambda-t)^2<.00004t^2,\quad
 3.187\le t\le3.194 .
\]
The [rational checker](checks/order.py) verifies the following numerical inequalities. Its [output](checks/order.txt) rounds the upper and lower bounds outwards.

## Four suffice

When $\lambda\le7$, use the [quartic](Quartic.md). For a term of that expansion with $n=p+\#s\ge1$ the conditional expectation of the ordered sum differs from $\lambda^n b_s$ by at most
\[
 (\widehat b_s-b_s)7^n+
 {n\choose 2}p_{\max}\widehat b_s\,7^{n-1},
 \qquad \widehat b_s=\prod_j (b_{s_j}+10^{-8}),\quad
 p_{\max}=2.1\cdot10^{-8}.
\]
Indeed for distinct indices the product expectation factors, and each of the four single-label moments differs from its reference by at most $10^{-8}$ in prime units. All four references exceed $10^{-8}$. In the unrestricted sum a specified colliding pair of indices costs at most $p_{\max}\lambda^{n-1}$ in the product of the $p_i$. Sum with absolute coefficients $|\alpha_{p,s}|/t^z$. The cost is below $.000002$.

Let $D$ be the derivative of $R(\lambda,t)$ in its first argument at $\lambda=t$. In powers of $y=\lambda-t$, the absolute coefficients at orders one through four are bounded by $.043,.041,.0033,.00354$. To see this, replace each $\lambda^n$ term by $\binom{n}{j}t^{n-j}$ for the order $j$ coefficient and use both endpoints of the allowed $t$ interval term by term. Since $|y|\le4$, the contribution of orders two through four is at most $.12y^2$. Using $R(t,t)<.042652$ gives
\[
 \mathbb E[V_0(1-Y/t)\mid n_{\rm original},g]
 \le .042654 + D y +.12 y^2 .
\]
For $\lambda>7$ the same bound follows from the mean negative score cost alone. In fact the left side is at most $1+.017\lambda/t$. Compare at $y=7-3.194$ with $.042654-.043 y+.12 y^2$ and use the derivative thereafter.

Now $\mathcal E y=t(1-m)$. Adding the exact signed mean minus mass, the upper bound is
\[
 .999132-.99999+1.00001(.042654)+.043(3.194)10^{-5}
                 +.12(.00004)(3.194)^2 <.041847 .
\]
This even leaves $.00015$ for an excess in the weighted conditional quartic on $\lambda\le7$ within this comparison class.

## Three can fail

Use independent replacements for $\lambda$ outside $[2.7,3.6]$. Inside this interval let $l$ be the number of eligible indices and $p$ the largest of their $p_i$. Set $s=l p$. Since $1/p_i$ differs by at most $10^{-8}$ from the same $B(1)\ge5\cdot10^7$,
\[
 \lambda\le s\le\lambda+10^{-10},\qquad l>10 .
\]
Set $a=s-p,\ b=(s-p)(s-2p)$ and
\[
 w_9=(b-4a+6)/42,\qquad w_2=3+6w_9-a,\qquad w_3=1-w_2-w_9.
\]
Choose a count $L$ with probabilities
\[
 \Pr(L=j+1)=s\, w_j/(j+1)\quad(j=2,3,9),\qquad
 \Pr(L=0)=1-\sum_{j=2,3,9}s\,w_j/(j+1).
\]
The checker encloses all probabilities on intervals of width $.001$ in $\lambda$ and finds them positive. The $w_j$ sum to one, with first moment $a$ and second falling factorial moment $b$. Therefore
\[
 \mathbb E(L)_d=(l)_d p^d,\qquad d=1,2,3
\]
using falling factorials. Pick a uniform subset of size $L$ from the $l$ labels. The identity gives probability $p^d$ of including any $d$ specified labels through order three. Inclusion and exclusion gives all their joint bit probabilities.

Independently keep each selected $i$ with probability $p_i/p$ and use the kept bits as prime indicators. Draw the integer values independently from the prescribed eligible marginals conditioned on these bits. This proves agreement through order three for the actual integer marginals.

An empty initial subset stays empty. Conditional on the final mask of zeros the mean score divided by $t$ is at most $.667\lambda/t$, by the same conditional nonprime calculation as in Comparison §4. Hence inside the chosen interval the expected empty-group term is bounded **below** by
\[
 \Pr(L=0)(1-.667\lambda/3.187)\ \ge\ .052-.055(\lambda-t)
\]
using the same interval calculation. Outside the interval the independent rule gives a contribution above $-.02$. For $\lambda\le4$ this follows by nonnegativity, and beyond four use $e^{-4}<.02$, $.667(4)<3.187$ and monotonicity of $\lambda e^{-\lambda}$. On both outer intervals $.052-.055y-y^2<-.02$. Thus the quadratic lower bound holds everywhere, giving
\[
 \Theta\ge .999131-1.00001+.052(.99999)-.055(3.194)10^{-5}
                      -.00004(3.194)^2 >.05071.
\]
The construction explains why transferring even very precise individual pair and triple frequencies from a product law would not automatically settle the empty-group inequality. Information about linked values at the original argument could still be stronger than such frequency predictions.
