# A fourth-degree test on the original shifts

**Sufficient condition.** It is enough for one signed sum $\Delta$ of terms involving two, three or four different labels to be at most $0.000205$. This remains unproved. It uses the actual integers at the same argument throughout. The [Lean comparison](formal/README.md) requires no independence of arithmetic variables.

Use $m,H,t,\mathcal E,C,Y,\mu$ from [the comparison](Comparison.md). Put $g(u)=\min(f(u),1)$ on composites and $g=0$ on primes. Let
\[
   x=(C-3)/3,\qquad w=\frac{\sum_{i\in g_0}g(T_i)}{t}-.665720
\]
at a group $g_0$. Clipping only large positive composite scores protects the fourth moment. No score is changed in the definition of $\Theta$.

## The pointwise step

Define the polynomial $Q(x,w)$ from the following coefficients of $10^9 Q$ in increasing powers of $x$, then add $10^{-6}(1+x^4)$ to $Q$.

| Power of $w$ | Constant | $x$ | $x^2$ | $x^3$ | $x^4$ |
|---|---:|---:|---:|---:|---:|
| 0 | 30827 | −7370568 | 101601978 | −161736396 | 68876029 |
| 1 | 1586680 | 158583642 | −469037829 | 290630933 | 0 |
| 2 | 23802204 | −142154824 | 200493196 | 0 | 0 |
| 3 | 87131994 | −235638958 | 0 | 0 | 0 |
| 4 | 92964107 | 0 | 0 | 0 | 0 |

For **every** natural count $C$ and real $w$,
\[
  Q(x,w)\ge 1_{C=0}(1-.665720-w)\ge 1_{C=0}(1-Y/t)
\]
where only the second inequality uses the definition of $w$. Consequently
\[
   \Theta\le\mu+\mathcal E[Q-1].
\]
The checked bound follows from $\mu\le.999132$ and $\mathcal E[Q-1]\le-.957132$.

For counts zero through nine, subtract the required right hand side and complete squares in $w$. For $C\ge10$ divide through by $x^4$, put $w=x y$ and use the degree-four Bernstein basis at $7/(3x)\in(0,1]$. Its five coefficient polynomials are nonnegative quartics in $y$. Both [Lean](formal/BiasQuartic.lean) and [rational arithmetic](checks/quartic.py) check the whole domain. The exploratory search used a linear program on integer counts and real score samples, adding violated points. A simple square gave an independent reference value near $.0425$. Allowing the full quartic and clipping as above gave a lower price. Only the displayed, rounded polynomial and its proof enter the argument.

## Expansion with no independence assumption

For $p\ge0$ and a nondecreasing list $s=(s_1,\ldots,s_b)$ of positive integers, define $J_{p,s}$ pointwise on a group. Sum over ordered distinct labels
$i_1,\ldots,i_p,j_1,\ldots,j_b$ in it, with summand
\[
 \prod_{\ell=1}^p 1_{T_{i_\ell}\ {\rm prime}}
   \prod_{\ell=1}^b g(T_{j_\ell})^{s_\ell}.
\]
Use $n=p+b$, $z=\sum s_\ell$. The empty product contributes one. Define coefficients $\alpha_{p,s}$ by expanding $Q$ as a polynomial in $C$ and $\sum g(T_i)/t$,
\[
 Q=\sum_{h,z} c_{hz} C^h\left(\sum g(T_i)/t\right)^z,\quad
 \alpha_{p,s}=\sum_h c_{hz} S(h,p)
         \frac{z!}{\prod_\ell s_\ell!\prod_j m_j!},
\]
where $S(h,p)$ counts partitions of $h$ objects into $p$ nonempty sets and $m_j$ counts appearances of $j$ in $s$. Group slots with equal indices. Since a prime and a nonzero composite score cannot occupy the same label, this gives exactly
\[
 Q=\sum_{p,s}\frac{\alpha_{p,s}}{t^z}J_{p,s}.
\]

Use rational reference values $b_1,\ldots,b_4$ from the $g$ rows of [Marginal](Marginal.md), taking the lower endpoints. Write $b_s=\prod b_{s_\ell}$ and
\[
 R(\lambda,t)=\sum_{p,s}\alpha_{p,s}\lambda^n b_s/t^z .
\]
The missing condition is
\[
 \boxed{\displaystyle
 \Delta=\sum_{n\ge2}\frac{\alpha_{p,s}}{t^z}
         \left(\mathcal E J_{p,s}-t^n b_s\right)\le .000205.}          \tag{1}
\]
Here the sum ranges over all $p,s$ with the stated $n=p+b$ constraint. The reference is just a list of numbers. Any finite-size difference arising from distinct label selection belongs to $\Delta$. The [exact coefficients](checks/quartic.txt) comprise eight pair, seven triple and five four-label terms. At $t=3.187$ the contributions to $R(t,t)$ of sizes zero through four, rounded to six decimal places, are respectively
\[
       1.035295,\quad -2.699484,\quad 2.904941,\quad -1.562468,\quad .364367.
\]
The sum is small because of cancellation. The difference between its value and the threshold does **not** measure how close the arithmetic is to a proof.

On $[3.187,3.194]$ the derivative of $R(t,t)$ is negative by bounding the terms of its Laurent polynomial at endpoints. Its value is below $.042652$. In $\mathcal E[Q-1]$ the empty coefficient is $\alpha_{0,()}-1\in(0,.036)$, multiplying the actual mass $m\le1.00001$. The prime term is exact by $\mathcal E C=t$. The remaining single-label terms cost at most $10^{-8}\sum_{j=1}^4|\alpha_{0,(j)}|/t^{j-1}$ in error. Together the mass and single-label errors are below $.0000004$. Thus (1) implies
\[
 \mathcal E[Q-1]\le -.957348+.0000004+.000205<-.957132.
\]

[Research Workspace](rw/combined.rw) checks the resulting implications under the [declared assumptions](rw/combined.json), including (1). On the actual progression every tuple in (1) has a single argument, so
\[
    c_iT_i-c_jT_j=h_i-h_j
\]
for every pair of its labels. We have no bound on (1) using those identities. The [conditional model comparison](Order.md) separately checks how much information suffices within the class of redraw laws.
