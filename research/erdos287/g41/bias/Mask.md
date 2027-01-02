# The actual rough-label mask and a conditional resampling test

For the original G41 progression, the indicator \(B_i\) records that
\(T_i\) is squarefree and every prime factor exceeds \(Y=X^\eta\),
where \(\eta=10^{-8}\). Put \(I_i=1_{T_i\ {\rm prime}}\) and
\[
 p_i=\frac{\langle I_i\rangle}{\langle B_i\rangle},\quad
 W_i=p_i^{-1},\quad
 \lambda_g=\sum_{i\in g}p_i B_i,\quad
 {\cal E}F=\frac1{11}\left\langle\sum_g F_g\right\rangle,\quad
 t=\frac H{11},\qquad H=\sum_i\langle I_i\rangle .
\]
The brackets are the original weights \(P^2/(N_0 I^k)\) and
\({\cal E}1=m=\langle1\rangle\). In particular \({\cal E}\lambda=t\)
exactly, without normalizing \(m\) to one.

**Conditional paper result.** The ordinary short-row estimates and
the single-label input \(|W_i-\mathcal B(1)|\le10^{-8}\) give
\[
 {\cal E}\lambda^2\le1.00003t^2,\qquad
 {\cal E}(\lambda-t)^2\le .00004t^2,\qquad m>.9998 .                 \tag{1}
\]
Here \(\mathcal B\) is the continuous rough density in §3. The
single-label input can itself be derived from the filtered one-prime
estimate in §4. No joint distribution theorem for prime pairs is used.

With the single-label profile transfer of [Score](../credit/Score.md),
independently redrawing each eligible label from its own weighted
integer distribution conditional on eligibility gives
\(\Theta_{\rm redraw}<.025\). This last result concerns a comparison
law. The original labels satisfy \(c_iT_i-c_jT_j=h_i-h_j\), an identity
which separate redraws need not preserve. No bound of .042 on the
actual occupied score follows here.

## 1. Scale and complete-cycle weights

Use [G41, sample and harmonic estimates](../Theorem.md),
[the position construction](../../g39/Setup.md) and
[Removal §§1 and 4](../alternate/reserve/Removal.md).
Take \(k=11\cdot2^{4079}\), \(M\ge 2^{2^{10000\cdot4083\,k^2}}\)
and \(X=SM/D\), where \(S,D\) are the spacing and slope of G41.
Write \(V=\log X,\ Z=2^{k^{3/2}}\), \(W=\prod_{p\le Z,p\ne p_*}p\),
\(W'=[W,p_*]\), and \(\rho=\varphi(W)/W\), omitting any reference
to \(p_*\) when absent. The common reservation exceeds \(k^2\) and is
less than \(X^{10^{-12}}\). Its roots are distinct, because the shifts
were chosen distinct modulo \(p_*\). All primes of the slope parameter
\(D\) divide \(W\). At every prime outside \(W\) the tested forms have
distinct single roots. We have
\[
 k=11\cdot 2^{4079},\quad 2828<\log k<2831,\quad
 \log V>2\cdot10^7 k^2,\quad
 \log(10D),\log W<V^{.005},\quad N_0=.002X/W.
\]
Indeed \(V>(\log M)/2\) and
\(\log\log M\ge(10000\cdot4083\,k^2)\log2+\log\log2\).
The bounds \(D<k^{1000 k^3}\) and \(\log W\le4Z\) fit these
inequalities, while \(\log p_*\le(\log M)^{.4}<10^{-12}V\).
In particular \(Z<X^{10^{-14}}<Y\), and every value lies between
\(X\) and \(10DX\).

Use the single class modulo \(W\) from G41 on
\(2.997X<n\le2.999X\), with \(k/11\) labels per group. Put
\(\ell=\log k,\ h=.01249V/(k(\ell-19)),\ Y_0=10^{-14}V\) and
\(y(q)=1_{\log q\le Y_0}/(1+\log(q)/h)\). The sums
\(I=\sum y(q)^2/q,\ J=J_1=\sum y(q)/q\) run over integers coprime
to \(W'\). The polynomial is
\[
 P(n)=\sum_{\rm rows}\prod_i\left(y(q_i)
                  \prod_{p\mid q_i}(1/p-1_{p\mid T_i(n)})\right) .
\]
Put \(d=J^2/(\rho V I)\), \(T=kd\), so \(35<T<35.122\).
For the last upper bound substitute \(\ell<2831\) into the increasing
upper estimate
\(.01249(\ell-18.999)^2/((1-10^{-10})(\ell-19))\).
Each row of \(P\) has squarefree product through \(X^{.0125}\)
coprime to \(W'\), with each coordinate through \(X^{10^{-14}}\).
No power \(I^k\) is approximated.

Let \(E_0\) denote expectation in a complete cycle, with independent
uniform residues **over primes**. At any one prime the label roots
are disjoint. For a set \(A\) of \(b=0,1,2\) labels, let \(S_A\) mean
no hit on those labels at any prime in \((Z,Y]\) other than \(p_*\).
Put \(A_b=E_0(P^2\mid S_A)\), independent of the particular labels by
symmetry, and \(M_b=J^{2b}I^{k-b}\). Then
\[
                    |A_b/M_b-1|<10^{-8}.                           \tag{2}
\]
Indeed avoiding those roots gives each ordinary root probability
\(1/(p-b)\), and all row primes are among the tested primes.
The proof of [Price (15)](../../g39/Price.md) applies with
G41 parameters. Match ordinary factors across the two rows at cost
\(1/p\), allowing only the selected labels to contribute reciprocal
factors separately. The unrestricted nonnegative sum is \(M_b\).
In the lower estimate the cost of a repeated prime is at most
\((k+3)^2\sum_{n>Z}n^{-2}<10^{-12}\). The ordinary sum of logs
has mean below \(.0124901V\) and variance at most \(1.01khY_0\),
with the G41 values above.
Even allowing the \(2b\le4\) selected coordinates leaves a margin
\(.000009V\). Thus the cutoff costs less than
\(1.01(.01249)10^{-14}/(2809(.000009)^2)<10^{-9}\).
Each local two-row expectation differs from the matched reference by
at most \(10/p^2\), including different ordinary labels. Expanding
the error factors and removing those primes from the rows costs at
most \(\prod_{p>Z}(1+10(k+1)^2/p^2)-1<10^{-9}\) relative to \(M_b\),
since the weights decrease upon adjoining a prime. This gives (2).
For \(r\) specified block hit primes instead of no hits, we also use
\[
 E_0(P^2\mid\text{exact sets of hits on the } b\text{ labels})
       \le 1.00001\,9^r M_b .                                      \tag{3}
\]
At a forced prime remove its assignments in both rows, at absolute
cost at most \(2+(k-1)/p\le3\) per row including absence.
The same upper reference calculation on the remaining primes, using
absolute local expectations, proves (3).

## 2. Transferring eligibility and its pair upper bound

Define
\[
       \mathcal M(y)=\prod_{p\le y}(1-1/p),\qquad
       L=V\mathcal M(Y),\qquad \alpha_i=A_1/(I^k\rho V).
\]
The subscript of \(\alpha_i\) indicates the selected label. By (2),
\(|\alpha_i/d-1|<10^{-8}\). The estimates we need are
\[
 \left|\frac{\langle B_i\rangle}{L\alpha_i}-1\right|<10^{-70},
 \qquad
 \langle B_i B_j\rangle\le(1+10^{-7})L^2d^2\quad(i\ne j).           \tag{4}
\]

First ignore squarefreeness. In the complete cycle include avoidance
of the reserved prime as a separate factor \(R_A\), equal to one
if there is no reservation. It is independent of \(P\) and the
block hits. The probability of \(S_A\) and \(R_A=1\) is exactly
\(\mathcal M(Y)/\rho\) for \(b=1\), and at most its square for \(b=2\).
This holds on either side of the wheel cutoff for \(p_*\), since
\(1-2/p\le(1-1/p)^2\). This calculation only prices simultaneous
congruences on the original argument.

To transfer this complete-cycle estimate, use the even and odd
binomial truncations on the blocks from Removal §4. For
\(\eta/2^{j+1}<\log_X p\le\eta/2^j\) within the tested block range,
let \(s_{ij}\) be the number of hits at label \(i\), and put
\[
 d_j=4096+2j,\quad U_{ij}=\sum_{r=0}^{d_j}(-1)^r\binom{s_{ij}}r,
 \qquad L_{ij}=U_{ij}-\binom{s_{ij}}{d_j+1}.
\]
Then \(L_{ij}\le1_{s_{ij}=0}\le U_{ij}\). The product of the upper
factors majorizes \(1_{S_A}\). A minorant is that product minus the
sum over one factor at a time of \(U_{ij}-L_{ij}\) times all the
other upper factors, by telescoping. Both inequalities persist after
multiplication by \(R_A P^2\).

Relative to no hits, each specified prime choosing one of the
\(b\) roots costs \(1/(p-b)\). Each block has
\(\sum 1/(p-2)<1\) by the reciprocal-prime bound in Removal §4
(the lower endpoint of the last nonempty block exceeds \(\sqrt Z\)
or equals it). A nonempty block with nonzero upper factors has
more than \(d_j\) hits in total. The same is true of the designated
difference in a correction term. For \(r\) hits the absolute binomial
cost is at most \(2^r\), each prime has at most two owners and (3)
costs \(9^r\). Thus each nonempty block costs at most
\[
      e_j=\sum_{r>d_j}72^r/r! < 2\cdot10^{-4096-2j}.
\]
The last inequality follows from \(r!\ge(r/e)^r\).
Multiplying \(1+e_j\) over blocks and allowing at most two choices
of designated label in each correction shows that the gap between
the two complete-cycle bounds is below
\(10^{-100} M_b\Pr(S_A,R_A=1)\). The central value being bracketed is
\(A_b\Pr(S_A,R_A=1)\).

Each expanded modulus has exponent at most
\[
 .025+2(8197\eta)+10^{-12}<.026 .
\]
Indeed the even sieve costs \(8196\eta\) per label and an extra odd
term costs at most \(\eta\). The last exponent is for the reservation
if selected. At the other primes a squarefree modulus \(q\) fixes one
root per prime or has no compatible assignment. The sum of absolute
coefficients is bounded by
\(10^6(1+V)^{2k+2}(10^9 k)^{\omega(q)}\) by the assignment count in
Removal §4. There are at most \(2V\) nonempty block ranges, each
selected prime can belong to a subset of at most four rows with one
label, and stripping selected factors costs at most \(J^k\le(1+V)^k\)
per row of \(P\). The reservation adds at most three nonzero
choices separately. For the other primes
\((10^9k)^{\omega(q)}\le q^{1/(10k)}\) since all exceed \(Z\).
Each compatible term has an endpoint error at most one by the
Chinese remainder theorem on the sampled wheel class. Summing through
\(X^{.026}\) and dividing by \(N_0 I^k\) costs below \(X^{-.96}\),
using \(I\ge1\) and the scale inequalities in §1. The same argument
with no blocks transfers (2) at \(b=0\), giving
\[
                       .99999<m<1.00001.                           \tag{5}
\]

For the single-label lower estimate remove repeated primes exceeding
\(Y\). There are at most \(2N_0/(Y-1)+X^{.51}\) such arguments by
counting the single class modulo each \(p^2\), since
\(p\le\sqrt{10DX}\). The pointwise bound
\[
 |P|\le J^k2^{2kV/\log Z},\qquad P^2<X^{10^{-40}}
\]
follows from expanding the selected divisors. At most \(2kV/\log Z\)
distinct row primes divide the product of all forms, each selected
prime has a unique owner, and each selection costs at most \(J^k\).
The normalized loss is below \(X^{-10^{-9}}\). For the pair upper
bound no repeats need be subtracted. Since §3 gives
\(L>10^7\) and \(d>35/k\), the additive errors are all negligible
even relative to \(L^2d^2\). These calculations prove (4).

## 3. Matching the continuous rough density

Set \(\mathcal B(v)=0\) for \(v<\eta\) and
\[
 \mathcal B(v)=\frac{1+\int_\eta^{v-\eta}\mathcal B(s)\,ds}{v}
           \quad(v\ge\eta).
\]
For \(w(u)=\eta\mathcal B(\eta u)\), this gives \(w(u)=1/u\)
on \([1,2]\) and \((u w(u))'=w(u-1)\) thereafter.
For integer \(n\ge2\) and \(u\in[n,n+1]\),
\[
 w(u)=\frac n u w(n)+\frac1u\int_n^u w(v-1)\,dv .
\]
The range on this interval is contained in the previous range.
Its diameter is at most the preceding diameter divided by \(n+1\),
since the weight on the average of previous values is at most
\(1/(n+1)\) and \(w(n)\) belongs to that range. The ranges are
nested closed intervals starting with \([1/2,1]\). Their common
point \(l\) satisfies
\[
       1/2\le l\le1,\qquad |w(u)-l|\le1/(n+1)!
               \quad(n\le u\le n+1,\ n\ge1).
\]

Define \(\gamma=-\int_0^\infty e^{-y}\log y\,dy\).
The Laplace integral \(F(s)=\int_1^\infty e^{-su}w(u)\,du\)
satisfies \(-F'(s)=e^{-s}(1+F(s))/s\), by integrating the defining
recurrence. Hence
\[
 \log(1+F(s))=\int_s^\infty e^{-y}\frac{dy}{y}
             =-\log s-\gamma+o(1)\quad(s\downarrow0)
\]
by integration by parts. Scaling the integral gives \(sF(s)\to l\),
so \(l=e^{-\gamma}\). In particular the error in replacing
\(\mathcal B(1)\) by \(e^{-\gamma}/\eta\) is below \(10^{-100}\).

The same constant occurs in \(\mathcal M\).
The reciprocal-prime estimate in Removal §4 gives, for \(u\ge y\ge4\),
\[
 \left|\sum_{y<p\le u}\frac1p-\log\frac{\log u}{\log y}\right|
      \le12/\log y .
\]
The extra logarithmic terms of order at least two have tail at most
\(2/(y-1)\). Thus \(-\log\mathcal M(y)-\log\log y\) tends to a
constant \(c_0\), with error at most \(14/\log y\) for large \(y\).
To identify the constant, integrate \(-\log\mathcal M(e^x)\)
against \(s e^{-sx}dx\) on \(x>0\). By scaling, the result is
\(-\log s-\gamma+c_0+o(1)\). Expanding at the primes gives
\(\log\zeta(1+s)+o(1)=-\log s+o(1)\) by the integral test.
Indeed the terms with power one agree exactly and those of power at
least two agree in the limit by absolute summability. This proves
\(c_0=\gamma\) without a zero-free hypothesis. At \(y=Y\), the
bound \(14/(\eta V)<10^{-120}\) now gives
\[
   10^7<L<2\cdot10^8,\qquad
   |L-\mathcal B(1)|<10^{-90}.                                     \tag{6}
\]

## 4. The one-label ratio and the mask moments

Assuming \(|W_i-\mathcal B(1)|\le10^{-8}\), (6) already gives
\(|p_i L-1|<10^{-12}\) for every label. The same hypothesis can be
obtained from the filtered one-prime transfer, without transferring
a full rough factor profile.

In fact [Removal §§2–4](../alternate/reserve/Removal.md)
gives, on retaining only the prime term,
\[
                |\langle I_i\rangle-\alpha_i|<k^{-5}.              \tag{7}
\]
The moving support of \(P^2\) is only \(X^{.025}\). At a prime
anchor its own indicators are zero. Every compatible marked product
\(q\) at other labels selects one unit class for \(T_i\) modulo
\(F_i q\), with \(F_i=(D/c_i)W,\ \varphi(F_i)=\rho F_i\).
These moduli avoid the common reservation. They are below
\(X^{.026}\) since \(\log F_i\le2V^{.005}\).
The weighted prime discrepancy immediately preceding and following
Removal (7), with coefficient bound
\(100(1+V)^{2k}\tau(F_i q)^{2k+1}\) from its §4, costs below
\(\exp(-.2V^{.1})\) after normalization.
The \(1/\varphi(q)\) main terms recombine to \(A_1\), since the
conditional ordinary roots have probability \(1/(p-1)\). The
prime integral over the image interval of length \(N_0 F_i\) is
within relative \(\log(10D)/V<V^{-.995}\) of \(N_0 F_i/V\).
Together these estimates give (7). The factor \(A_1\) is exactly the
same as in the single-label estimate of (4). Taking the ratio in
(4) and (7), and using \(\alpha_i>(1-10^{-8})35/k\), proves
\(|W_i-L|<10^{-60}\).

For the remainder it suffices to use \(|p_i L-1|<10^{-12}\)
and \(p_i<3\cdot10^{-8}\), by (6) and \(e^{-\gamma}\ge1/2\).
From (2) and (7), \(.99999T<H<1.00001T\), so \(3<t<3.2\).
Since \(B_i^2=B_i\) and the groups have equal sizes, (4) gives
\[
 \begin{aligned}
 {\cal E}\lambda^2
 &=\frac1{11}\sum_i p_i\langle I_i\rangle
   +\frac1{11}\sum_g\sum_{\substack{i,j\in g\\i\ne j}}
                       p_i p_j\langle B_iB_j\rangle\\
 &\le 3\cdot10^{-8}t+
       (1+10^{-6})\left(\frac{T}{11}\right)^2\\
 &\le\left(10^{-8}+\frac{1+10^{-6}}{.99999^2}\right)t^2
       <1.00003t^2 .
 \end{aligned}
\]
Cauchy gives \(m\ge t^2/{\cal E}\lambda^2>.9998\) independently of
the lower estimate in (5). Finally,
\({\cal E}(\lambda-t)^2={\cal E}\lambda^2+(m-2)t^2<.00004t^2\)
by (5). This proves (1), including the looser bounds \(1.0002\)
and \(.00021\) requested for the comparison.

## 5. Independent redraw conditional on the actual mask

For every \(i\), put
\[
       r_i=\frac{\langle f(T_i)\rangle}{\langle I_i\rangle}.
\]
For the original signed score, the single-label profile argument in
[Score](../credit/Score.md) gives
\[
                           .994<r_i<1.005 .                         \tag{8}
\]
Here are the details for using both signs. The [grid 672 calculation](../credit/checks/price.txt)
encloses the ideal signed integral between .99434978 and 1.00397933.
For each sign use the fixed-bin, ordered-slot transfer of Score and
[OneLargeCount §§2–3](../alternate/correlation/OneLargeCount.md),
with its factorial denominator and no tests on other labels.
As in Score, at most \(20\cdot21^{20}\) choices with coefficients
at most \(10^{12}\) fit its error allowance. The repeated-prime
tuples add at most \(10^{12}\) per integer since the factorial
denominator absorbs orderings. Removing them costs at most
\(10^{12}X^{-10^{-9}}\) in brackets by §2. For the lower bound on
either sign the normalization \(x_j\mapsto x_j/\xi\), where
\(\xi=\log_X T_i\in[1,1+10^{-100})\), can lose only strips of width
\(3\cdot10^{-100}\) at the bin endpoints. For any given strip
eliminate a different coordinate using the sum. Its integral loss
is bounded by that width times \(21^{20}\), since every normalized
size in the ideal bins is at least \(1/21\). Even summing 40 strips
per profile and all the preceding coefficient and profile bounds
costs less than \(10^{-20}\). The size factor \(1/\xi\) also costs
less than \(10^{-20}\). All scored values avoid the short row primes,
so the same \(\alpha_i\) occurs in both signed parts and in (7).
The per-sign integral replacement error below \(10^{-8}\) in Score
and the remaining errors below \(k^{-5}\) per label are absorbed
by the slack in (8).

For each original argument, retain every label with \(B_i=0\)
unchanged and independently redraw those with \(B_i=1\) from
\[
    \Pr(T_i'=v\mid B_i=1)
          =\frac{\langle 1_{T_i=v}B_i\rangle}{\langle B_i\rangle}.
\]
The outer argument keeps its original bracket weight. Each label's
marginal is unchanged. For \(Y'_g=\sum_{i\in g} f(T_i')\) and
\(U'_g\) the indicator of a prime among the new labels of group \(g\),
define \(\Theta_{\rm redraw}={\cal E}\,{\mathbb E}'[U'_g(Y'_g-t)]/t\),
where \({\mathbb E}'\) averages only the redraw at the fixed argument. All primes and all nonzero scores are on
eligible labels, so a redrawn label has hit probability \(p_i\)
and mean score \(p_i r_i\). On a given group write
\(e_g=\prod_{i\in g:B_i=1}(1-p_i)\le e^{-\lambda_g}\). This is
exactly its conditional probability of having no prime.
Conditional on that event its mean total score is
\[
        \sum_{i\in g:B_i=1}
             \frac{p_i(r_i-1/3)}{1-p_i}\ \ge\ .66\lambda_g .
\]
The inequality uses the prime score \(1/3\) and (8).
Taking the full mean and subtracting the contribution from groups
with no prime gives
\[
 \Theta_{\rm redraw}
 \le 1.005-m+.34{\cal E}e_g-
                  \frac{.66}{t}{\cal E}\big[e_g(\lambda_g-t)\big].
\]
Taylor's formula on \([0,\infty)\) bounds the second derivative of
\(e^{-x}\) by one. Thus, even using the weaker variance bound,
\[
 {\cal E}e_g\le e^{-t}\{m+t(m-1)\}
                   +\tfrac12{\cal E}(\lambda-t)^2
   < .05(1.00001+3.2\cdot .00001)+.000105(3.2)^2<.0511 .
\]
Use \(e_g^2\le e_g\), Cauchy and (1) in the last term. This gives
\[
 \boxed{\displaystyle
 \Theta_{\rm redraw}
 < .0052+.34(.0511)+.66\sqrt{.0511\cdot.00021}<.025 .}
\]
Only the final redraw calculation assumes independence of the labels,
and there it is part of the explicitly constructed comparison law. The
mask second moment and the one-label transfers refer to the actual
integer progression.

The accompanying checks/mask.py reproduces the grid 672 calculation
and checks the final numerical inequalities using exact rational
arithmetic. The saved output is checks/mask.txt. It does not certify
the analytic transfers. [Comparison](Comparison.md) sharpens the redraw bound to .017 using the finer single-label estimates. To check the constants above from the research root use

    bash g41/wide.sh - <g41/bias/checks/mask.py
