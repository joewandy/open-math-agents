# A short nonnegative proxy for the original occupied-score bias

**Conditional paper bound.** For the actual G41 signed score, the argument below gives
\(\Theta<0.360\). The target \(0.042\) remains open. This argument uses the
same progression and groups, the single-label paper transfer in
§§1–4 of [Removal](../alternate/reserve/Removal.md) and the product-profile extension
in [Score](../credit/Score.md). It does not use the joint residual estimate,
conditional independence of shifted labels, spectral theory or GRH.
Neither the analytic transfer nor this bound has been checked in Lean.

## A pointwise inequality

Use the notation of Score. Put \(\eta=10^{-8}, L=.2435, a=.24\).
Let \(B_i\) be the even block polynomial in Removal §4, including the
omission of the reserved prime. It is nonnegative since an even partial
alternating binomial sum with a positive upper argument \(m\) equals
\(\binom{m-1}{r}\) at truncation degree \(r\), with the out-of-range
coefficient taken to be zero. Write
\[
  Z_i=\sum_{\substack{d\mid T_i\\p\mid d\Rightarrow p>X^\eta}}
      \mu(d)(1-\log_X(d)/L)_+,\quad
  D_i=aB_i Z_i^2,\qquad B_g'=\sum_{i\in g} D_i.
\]
Here \(\mu(d)\) is the Möbius function. Every scored prime or composite has
\(B_i=1\) and a prime has \(D_i=a\). The reserved prime is below
\(X^\eta\) by Removal §1. With \(t=H/11\), at each \(n\),
\[
 \sum_g U_g(Y_g-t)
 \ \le\ (1/3-a)\sum_g C_g
       +\sum_{i:T_i\ {\rm composite}} (f_i-D_i)_+
       +\sum_g (B'_g-t)_+ .
\]
This holds even on empty groups, with the prime contribution exact on
the selected groups. Since \(D_i\ge0\), only the scored positive
composites enter the middle sum. In particular, arbitrary factorizations
with small prime divisors need no single-label profile transfer.

Let \(m=\langle 1\rangle\),
\(u=\langle\sum_i D_i\rangle/H\),
\(v=\langle\sum_iD_i^2\rangle/H\), and
\(K=\langle\sum_g\sum_{i\ne j\in g} D_iD_j\rangle/(tH)\) with ordered
distinct pairs. Cauchy applied to the absolute value gives
\[
 \frac{\langle\sum_g (B'_g-t)_+\rangle}{H}
 \le \frac12\left(u-m+\sqrt{m(m-2u+K+v/t)}\right).
 \tag{1}
\]
No sample mass or hit count is replaced by its prediction in this step.

## The short moments

The required bounds are
\[
 .9999\,a/L\le u\le1.0001\,a/L,\qquad
 v\le1.0001\,3a^2/(4L),\qquad K\le1.0001\,a^2/L^2 .
 \tag{2}
\]
For the expansion each selected modulus is squarefree with exponent at
most
\[
 .025+2(.00008196)+4L=.99916392 .
\]
The rounding proof of Removal §4 applies here. At a selected prime
choose a label and a nonempty subset of at most eight rows. The Möbius
weights have magnitude at most one, and each block choice is
determined by its primes. The bound
\(100(1+V)^{2k}(10^9 k)^{\omega(q)}\) suffices for the sum of absolute
coefficients at modulus \(q\), by summing the unselected factors of
\(P\) as there. Since all selected primes exceed the wheel cutoff,
\((10^9 k)^{\omega(q)}\le q^{1/(10k)}\). The total rounding error divided
by \(N_0I^k\) is below \(X^{-.0007}\) per label or pair. The resulting
complete cycle is a product over primes, with different label roots
disjoint at each prime.

The small and large factors of these polynomials now use disjoint
prime ranges. For \(b=1,2\) distinct selected labels, let \(S\) denote
no block hits on those labels. By Removal §4,
\[
  {\mathbb E}(P^2\mid\text{specified hit sets of total size }r)
     \le 1.00001\,9^r J^{2b} I^{k-b}.
\]
Replacing the block factors, of total degree at most two in the
\(B_i\), by \(1_S\) introduces a nonnegative error below
\(10^{-100} J^{2b}I^{k-b}\Pr(S)\).
Indeed on nonempty faulty blocks the absolute square costs at most
\(4^r\). Relative to no hits, the sum for a faulty block \(j\) is
bounded by \(\sum_{r>4096+2j}72^r/r!\), using at most two choices of
label, the conditional factor \(9^r\), and
\(\sum_{p\in j}1/(p-2)<1\). Each block with nonzero polynomial either has
no hits or exceeds the truncation. Multiplying the \(1+\)tail bounds
and subtracting one gives the claim. For \(b=1\) on \(S\) the exact
conditional expectation is the \(A_i\) of Removal, since all row primes
of \(P\) lie in the block range. Its sum divided by \(I^k\rho V\)
differs from \(H\) by at most \(k^{-4}\), by the same prime-only
transfer. This gives the lower bound without having to assume a lower
bound for every \(A_i\).

Write \(\gamma=-\int_0^\infty e^{-y}\log y\,dy\).
The no-hit probability for \(b=1,2\) is within relative \(10^{-10}\)
of \((e^{-\gamma}/(\rho\eta V))^b\). Indeed the two-root product differs
from the squared one-root product by relative \(O(1/Z)\) for wheel
cutoff \(Z\), and omitting the reservation costs \(O(1/k^2)\).
For the one-root product use
\(\sum_{p\le y}-\log(1-1/p)=\log\log y+\gamma+O(14/\log y)\)
for large \(y\), with absolute error bounded by \(14/\log y\).
For completeness the reciprocal estimate in Removal §4 gives
convergence of the difference with tail at most
\(12/\log y+2/(y-1)\). To identify its limit \(c\), take
\(s\int_0^\infty e^{-sx}\sum_{p\le e^x}-\log(1-1/p)\,dx\).
As \(s\downarrow0\) this equals \(-\log s-\gamma+c+o(1)\) by rescaling.
It also equals \(\log\zeta(1+s)+o(1)=-\log s+o(1)\), since the terms
with powers at least two are absolutely summable and the integral
test gives \(\zeta(1+s)\sim1/s\).

For the large-prime factors the complete-cycle expectation of \(Z_i^r\)
for \(r=2,4\) agrees up to absolute error \(10^{-30}\) with the
expectation for points of a Poisson process of intensity \(dx/x\) on
\((\eta,L]\). For \(Z_i^2 Z_j^2\), \(i\ne j\), the limiting calculation
uses two independent copies **only after counting the complete cycle**.
Here is a direct error check. In each expansion give a chosen prime the
nonempty set of copies in which it occurs. There are at most 15 masks,
and for two labels no mask can use both labels, since the roots are
distinct. The factor for each used prime is \(1/p\). Sum ordered
lists of \(r'\) distinct primes with divisor \(r'!\). Removing the
distinctness constraint costs at most
\(15^2 e^{285}\sum_{p>X^\eta}p^{-2}\) using \(\sum1/p<19\).
The unsigned integrand per choice of masks is a product of linear
ramps, decreasing in each log size and between zero and one.
Partial summation in one variable at a time costs at most
\(15e^{285}12/(\eta V)\) in total by Removal §4. The resulting ordered
integrals are the expectation of the same subset expansion for a
Poisson process, by its elementary factorial moments. Disjoint-label
integrals factor at this stage. Both errors together are below the
stated allowance at the G41 scale.

The next section shows that \(e^{-\gamma}/\eta\) times the Poisson
expectation for \(Z_i^2\) belongs to
\([(1-\eta/L)/L,1/L]\), and for \(Z_i^4\) is at most \(3/(4L)\).
Combining the preceding estimates with \(d=J^2/(\rho V I)\),
\(T=kd\), \(.99999T\le H\le1.00001T\), and at most \(k^2/11\)
ordered pairs gives (2). In particular the two-label upper allowance
before rounding is at most
\(1.00001(1+10^{-9})/ .99999^2<1.0001\).

## Two exact volume calculations

Let \({\cal P}_\epsilon\) be a Poisson process of intensity \(dx/x\) on
\((\epsilon,\infty)\). For \(t\ge0\) write
\[
 W_\epsilon(t)=\sum_{A\subset {\cal P}_\epsilon\cap(0,t]}
    (-1)^{|A|}(t-\textstyle\sum_{x\in A} x)_+,\qquad
 G_{r,\epsilon}(\mathbf t)=\frac{e^{-\gamma}}\epsilon
             {\mathbb E}\prod_{i=1}^r W_\epsilon(t_i).
\]
Set \(W_\epsilon(t)=0\) for negative \(t\).
The needed Poisson weight is \(W_\eta(L)/L\). For even \(r\), the
functional \(e^{-\gamma}\epsilon^{-1}{\mathbb E}|\ell(W_\epsilon)|^r\)
increases as \(\epsilon\) decreases, for any fixed real linear
combination of point evaluations or exponential integrals \(\ell\).
For \(0<\epsilon'<\epsilon\), no new points occur with probability
\(\epsilon'/\epsilon\), which already accounts for the full earlier
value. The remaining contribution is nonnegative.

Write \(s_A=\sum_{i\in A}s_i\) and \(S=\sum_i s_i\) for positive \(s_i\).
The Laplace transform in all variables is
\[
 \widehat G_{r,\epsilon}(\mathbf s)=
 \frac{e^{-\gamma}}\epsilon\left(\prod_i s_i^{-2}\right)
 \exp\left\{\int_\epsilon^\infty
       \left(\prod_i(1-e^{-s_i x})-1\right)\frac{dx}{x}\right\}.
\]
Indeed the transform of a translated ramp is \(s^{-2}e^{-s x}\)
and the product over points follows by the subset expansion. The
absolute bound \(t2^{\#({\cal P}_\epsilon\cap(0,t])}\) has moments of
polynomial growth at fixed \(\epsilon\), justifying the interchange.
By integration by parts,
\(\int_\epsilon^\infty e^{-s x}\,dx/x=-\gamma-\log(\epsilon s)+o(1)\).
Expanding the product gives the limiting transforms
\[
  \widehat G_{2,0}=\frac{1}{s_1s_2(s_1+s_2)},\qquad
  \widehat G_{4,0}=
   \frac{\prod_i(S-s_i)}{S\prod_i s_i\prod_{i<j}(s_i+s_j)} .
 \tag{3}
\]

For two variables the first transform is that of
\(G_{2,0}(t,u)=\min(t,u)\), by integrating over a common nonnegative
coordinate. For four variables use the edges of a complete graph on
four vertices. Each \(S-s_i\) is half the sum of the three edge sums
not incident to \(i\). Expand the four choices. Cancel selected edges
against denominator factors. No edge can be selected more than twice.
For each duplicated edge expand its extra numerator as a choice of
one of its two endpoint variables, cancelling that singleton denominator.
The result has only factors \(1/S\), \(1/(s_i+s_j)\) and \(1/s_i\),
with coefficient \(1/16\) for each term.

For each term assign nonnegative coordinates to the retained edges and
a common nonnegative coordinate \(z\) to \(1/S\). Each vertex has a
constraint that the sum of its incident coordinates plus \(z\) is at
most \(t_i\). At the vertices with cancelled singleton denominators it
is an equality. These are exactly the volumes with the indicated
Laplace transforms. Each equality can be solved for one edge with
Jacobian one, by taking an edge to a vertex with no equality. The
choice is possible by the cases below. After \(z\) is fixed the
remaining region has two free coordinates. At \(\mathbf t=(1,1,1,1)\),
the change of scale gives the common integral
\(\int_0^1(1-z)^2 dz=1/3\) times the area for unit bounds and \(z=0\).

| Remaining edge constraints | Terms | Unit area |
|---|---:|---:|
| Two disjoint edges | 6 | 1 |
| Two adjacent edges | 24 | \(1/2\) |
| One equality at a leaf whose neighbor has another edge | 72 | 0 |
| One equality at an internal vertex of a path of length three | 24 | \(1/2\) |
| Two equalities at adjacent vertices of a four-cycle | 12 | \(1/2\) |

The first two are a square and a triangle. A leaf equality saturates
the adjacent bound, forcing another free coordinate to zero. In the
path case, put \(u\) on the edge joining the internal vertices, leaving
the last free coordinate in \([0,1-u]\). In the cycle case put \(u\)
on the common edge of the equalities. The opposite edge then has
length in \([0,u]\). These inequalities also show continuity of each
volume at the diagonal, since after elimination the exceptional
boundary lines have area zero. The finite counts are checked by
square_volume.py. Thus the value of this continuous-at-the-diagonal
inverse kernel is
\[
 G_{4,0}(1,1,1,1)=\frac{6+12+12+6}{16\cdot 3}=\frac34.
\]
Scaling gives \(3t^3/4\) at the common value \(t\).

Here is a justification for using these transforms at individual
points. For \(t_0>0\), normalized positive kernels proportional to
\(e^{-t}(1-(e^{-t}-e^{-t_0})^2/2)^m\) are finite sums of exponentials
and converge to unit mass at \(t_0\), including against continuous
functions of polynomial growth. This follows by the substitution
\(y=e^{-t}\), since outside each neighborhood the decay in \(m\) is
exponential, while the normalizer grows at most as \(\sqrt m\).
For each such test, the monotonicity above and (3) bound the moment at
fixed \(\epsilon\) by the limiting volume integral. Taking \(m\to\infty\)
gives the fourth diagonal upper bound and the two-variable upper bound
in positive semidefinite order. For the latter one applies the same
argument to finite real linear combinations of these kernels at
different points. The kernels at fixed \(\epsilon\) are continuous and
of polynomial growth by the elementary moment bound above.

For the second moment this order bound implies
\[
 \frac{e^{-\gamma}}\epsilon{\mathbb E}
  |W_\epsilon(t)-W_\epsilon(u)|^2\le |t-u| .
\]
Consequently the monotone quadratic forms for point evaluations give
a continuous limiting kernel by polarization and Cauchy. Its Laplace
transform equals (3) by dominated convergence, and it equals \(\min(t,u)\)
pointwise by the same exponential approximations. Conditioning on the
smallest new point between two cutoffs now gives the lower estimate.
Indeed that point has density \(\epsilon' dx/x^2\) for
\(\epsilon'<x<\epsilon\). Including it changes the subset sum from
\(W_x(t)\) to \(W_x(t)-W_x(t-x)\). Therefore
\[
 0\le G_{2,\epsilon'}(t,t)-G_{2,\epsilon}(t,t)
    =\int_{\epsilon'}^\epsilon \frac{dx}{x}\frac{e^{-\gamma}}x
         {\mathbb E}|W_x(t)-W_x(t-x)|^2
    \le \epsilon-\epsilon'\quad(\epsilon<t).
\]
Letting \(\epsilon'\downarrow0\) gives \(t-\epsilon\le G_{2,\epsilon}(t,t)\le t\).
This completes both moment estimates.

## Paying only the positive composite excess

Pass to normalized log sizes \(x_j/\xi\) as in Score. For two factors
the second slot exceeds \(L\), so \(Z_i=\min(x_1,L)/L\) in the original
sizes. For three factors the last slot exceeds \(L\), and the subset sum
on the other two yields
\[
 Z_i=(\min(x_1,L)+\min(x_2,L)-L)_+/L .
\]
The indices are in nondecreasing order, so throughout every relevant
profile the last bin has lower endpoint above \(L\) in these two cases.
Both formulas are nondecreasing. Replacing the original log sizes by
the lower endpoints of the normalized grid cells therefore gives a
lower bound. For four or more factors use \(D_i\ge0\).
The resulting upper weight for \((f_i-D_i)_+\) can be implemented on
fixed **original** log ranges by using each bin's lower grid endpoint
in original coordinates, since \(x_j\ge x_j/\xi\) and the bound is
nondecreasing in the endpoint. Equivalently one may cut the original
ranges on the same fixed cell grid and compare the resulting upper
weight with the normalized one after integration. This avoids any
moving slot boundaries in the one-label transfer. The shrunken
score bins ensure the normalized log sizes are in the same bins up to
measure-zero faces. The additional choices of cells in the first two
slots are bounded by \(128^2\) for the grid used, well inside the
transfer error allowance in Score. Other profiles use its original
fixed bins. Dropping the repeated-prime exclusion only adds
nonnegative mass to this upper bound.

The integer check square_cost.py uses the same bounded cell weights
and unit-cube densities as price.py. With mesh \(1/(42\cdot64)\)
for the first two cases and \(1/(42\cdot16)\) thereafter, it gives

| Composite length | Upper integral in prime units |
|---|---:|
| 2 | .09490165 |
| 3 | .00804177 |
| 4 through 20 | .05174918 |
| Total rounded once | .15469259 |

By the single-label transfer the charge divided by \(H\) is at most
\(1.0001(.15469259)+10^{-6}\). With (1), (2),
\(m\le1.00001\), and \(t\ge .99999(35)/11\), the same
integer calculation gives \(\Theta\le .35952249\). Only the upper bound
on \(m\) is needed. For fixed \(x=-2u+K+v/t\), the expression
\(-m+\sqrt{m(m+x)}\) is increasing on \(m\ge\max(0,-x)\), since
\((2m+x)^2-4m(m+x)=x^2\). First set \(m=1.00001\) throughout (1).
The calculation then weakens the explicit negative term from
\(-1.00001\) to \(-.99999\), keeping the same upper bound.
The prime and composite costs alone exceed .042, so this particular
choice cannot close the target by improving its variance estimate.


## A limitation of the entire nonnegative square method

There is a lower bound on the **price of this pointwise inequality**.
It does not bound the actual \(\Theta\) from below. For any nonnegative
proxy with common prime value \(a\ge0\), its price, even before applying
Cauchy, is at least
\[
   1/3-a + \max(0,u-m).
\]
This follows by discarding the composite charge and summing positive
parts. For the class below, even perfect evaluation of that price
cannot reach .042.

Consider \(D_i=B_i\sum_\ell Q_{i\ell}^2\), where
\(Q_{i\ell}\) is an arbitrary real linear combination of squarefree
divisor indicators on the single label \(i\), using primes above
\(Y=X^\eta\) and divisors through \(X^{R}\), \(R\le.2437\).
Assume \(\sum_\ell Q_{i\ell}(0)^2=a\), where \(0\) means no large
divisor hits. The only transfer condition for this limitation is that
the one-label mean \(u\) differs from its complete-cycle value by at
most \(10^{-8}\), as holds for the particular proxy above. In the
complete cycle, for \(X_p=1_{p\mid T_i}\), the functions
\(\prod_{p\mid d}(1/p-X_p)\) on these same divisors are an orthogonal
basis. The divisor set is closed under taking divisors, and the squared
norm of one basis vector is \(\varphi(d)/d^2\). At zero it is \(1/d\).
Cauchy on the expansion therefore gives
\[
     Q_{i\ell}(0)^2
     \le {\mathbb E}Q_{i\ell}^2\,
        \sum_{\substack{d\le X^R,\ d\ {\rm squarefree}\\p\mid d\Rightarrow p>Y}}
        \frac{1}{\varphi(d)}.
\]

Write \(M(Y)=\prod_{p\le Y}(1-1/p)\) and \(\delta=.00005\).
The sum on the right is below \(.24381 V M(Y)\).
To see this, first replace \(1/\varphi(d)\) by at most
\(1.000001/d\), since \(\omega(d)\le R/\eta\) and each prime exceeds
\(Y\). Multiply the resulting rough harmonic sum by the harmonic sum
on \(m\le X^\delta\) with every prime at most \(Y\). The products are
distinct by unique factorization and their harmonic sum is at most
\(1+(R+\delta)V\). The unrestricted smooth harmonic sum is \(1/M(Y)\).
In the probability law proportional to these reciprocal weights, the
expected \(\log_X m\) is
\(\sum_{p\le Y}(\log p)/(V(p-1))\le\eta+10/V\) by Removal §4.
Markov gives a discarded fraction below .000201. Consequently the
desired sum is at most
\[
  1.000001(1+(R+\delta)V)M(Y)/(1-.000201)<.24381 V M(Y).
\]

On the no-block-hit event we have \(B_i=1\), its probability is at
least \(M(Y)/\rho\), and the conditional mean of \(P^2\) is \(A_i\).
The large and small prime ranges factor in the complete cycle. Using
\(\sum_i A_i/(I^k\rho V)\ge H-k^{-4}\) now gives
\(u\ge a/.24382-10^{-8}\). Minimizing the displayed price lower bound
over \(a\ge0\) leaves at least
\[
          1/3-.24382(1.00001+10^{-8})>.0895 .
\]
Any approach exploiting a more precise signed interaction of the
proxy with the actual prime counts falls outside this limitation.

## A diagnostic for signed proxies and the Cauchy step

Allow arbitrary real \(D_i\) on the same sample, including different
functions at different labels, and take \(a\) to be their weighted
average over prime hits. Let \(u,v,K\) be as in (1). Write
\(\mu_f=\langle\sum_i f_i\rangle/H\) and let \(R\) denote the actual
normalized composite charge \(\langle\sum_{i:\mathrm{composite}}
(f_i-D_i)_+\rangle/H\). The one-sided inequality with the Cauchy
conversion has price
\[
 F=1/3-a+R+\tfrac12(u-m+\sqrt{m(m-2u+K+v/t)}).
\]
The identical price is obtained by using deficits on empty groups,
paying \((D_i-f_i)_+\) on all composites and using Cauchy on
\((t-B_g')_+\). This follows by subtracting the two positive parts.

Use \(m\le1.00001\), \(t/m\le3.2\), and \(\mu_f\ge.994\).
The middle inequality follows from the lower ordinary matched-row
bound in g39/Price.md with the G41 harmonic error bounds in
g41/Theorem.md, which give \(m\ge.99999\) after rounding at support
.025, and \(H\le1.00001(35.122)\).
The last inequality uses the same single-label transfer as Score, this time
on both signs. The grid 672 lower integral in [the credit calculation](../credit/checks/price.txt) is
.99434978. The shrunken bins cost less than \(10^{-20}\) in the
integral. Indeed one can discard strips of width \(3\cdot10^{-100}\)
at each endpoint in each normalized coordinate. For any given strip
eliminate a different coordinate by the sum and use density at most
\(21^{20}\), weight at most \(10^{12}\), and fewer than \(20\cdot21^{20}\)
ordered bin choices before division by factorials. The size factor
\(1/\xi\) changes the integral by less than \(10^{-20}\) as well.
The positive squarefree profile lower bound drops repeated prime
tuples at negligible cost by the repeat estimate of Removal §4.
The prime and product transfers use the same \(A_i\), and summing
these costs divided by \(H\) preserves the stated lower bound.

Put \(z=u-m,\ c=3.2,\ A=1/3,\ \Delta=u^2-mK\), and
\(r=\sqrt{m(m-2u+K+v/t)}\). Then
\[
  r^2\ge z^2+a^2/c-\Delta,\qquad
  F\ge \max(A-a,-z)-.0061+(z+r)/2 .
\]
The first assertion uses Cauchy on prime labels, \(v\ge a^2\).
The second follows by retaining \(R\ge0\) and also
\(R\ge\mu_f-A-u+a\). For \(w=1/(1+c)\), take weights \(w,1-w\)
in this maximum, using the loss .0061 only on the second entry.
Since \((1-2w)^2+4cw^2=1\),
\[
 r\ge (1-2w)z+2wa-\sqrt{\Delta_+},\qquad
 F\ge w A-(1-w)(.0061)-\tfrac12\sqrt{\Delta_+}.
\]
In particular the price exceeds .0747 if \(mK\ge u^2\).

A sharper necessary condition for this method to work is
\[
                  F\le.042\quad\Longrightarrow\quad
                  u^2-mK>.0235 .
\]
Indeed let \(b=.0481\) and \(h=b+a-A\). The price assumption forces
\(0\le r\le\min(2b+z,2h-z)\). Squaring gives
\[
 \Delta\ge a^2/c+\max(-4b(b+z),\,4h(z-h)).
\]
If \(h\ge0\), the maximum is minimized at \(z=h-b\), so
\(\Delta\ge a^2/c-4bh\ge4b(A-(1+c)b)>.025\).
If \(h<0\), use \(z\le2h\) to obtain
\(\Delta\ge a^2/c+4h^2\ge4(A-b)^2/(1+4c)>.0235\).
This diagnostic applies to the conversion (1) even with exact inputs.
A proof retaining a further interaction with \(C_g\) or \(U_g\)
need not pay this price.

### A linear correction by the actual prime count

Under the probability measure dividing the bracketed sum over groups
by \(11m\), write \(c=t/m\le3.2,\ p={\mathbb E}U,\ B=B'_g\),
and \(J\ge {\mathbb E}C^2/c\). Suppose the mixed inputs used by a
proposed argument give \(\operatorname{Cov}(C,B)/c=a\) and
\(\operatorname{Var}(B)/c^2\ge a^2/c\). These are explicit conditions
on the method. Subtracting \(\beta C\) from \(U\) in the centered
product and using \(UC=C\) gives the Cauchy price
\[
 pz+\beta a+\sqrt{p(1-p)-2\beta c(1-p)+\beta^2c(J-c)}
                       \operatorname{sd}(B)/c .
\]
If the range of occupancy includes \(p=1-w\), \(w=5/21\), this
price at that point is at least \(pz+wa\) for every real \(\beta\).
Indeed the expression under the root is at least \(c(\beta-w)^2\)
by \(1-w\ge cw\) and \(J\ge c+1\), the latter satisfied by the
available \(J=14.475\). Combining the two lower estimates on the
prime and composite charge with weights \(w,1-w\) still yields
\(w/3-(1-w)(.0061)>.0747\). A proof using additional dependence
of the composite charge on the count could change the estimate.

## Reproduction

From the research root run the [volume enumeration](checks/square_volume.py) and the [profile estimate](checks/square_cost.py) in the offline worker. The [areas](checks/square_volume.txt) and [profile bounds](checks/square_cost.txt) are the corresponding outputs.

    bash g41/wide.sh - <g41/bias/checks/square_volume.py
    bash g41/wide.sh - 64 .24 .245 .25 .255 <g41/bias/checks/square_cost.py
