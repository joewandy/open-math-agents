# A sharper bound by choosing which pair of primes to sieve

This strengthens the conclusion of [LargeFour](LargeFour.md) to
\[
                \operatorname{Off}(B)<.354T .                         \tag{1}
\]
Here \(B_i\) is still the part of \(R_i\) with exactly four factors and largest log size at least .462. This is a paper bound on the actual G41 sample, with the reservation of [Removal](../reserve/Removal.md). It allows the complementary signed sum in LargeFour §7 to cost up to \(.326T\). That sum remains open.

We keep both smallest factors. If their log sizes are \(a\le b\), the remaining factors must both exceed \(X^{.474-a-b}\), because the largest log size is at most \(\xi-.474\) wherever the four-factor remainder is nonzero. For each of two simultaneous values there are now two different estimates. We can use its full prime profile or sieve after marking its two least primes. Choose the cheaper direction separately on every pair of size cells.

## 1. Exact one-site bounds

Use \(s=.012,L=.474,w=.450,h=.052001,\eta=10^{-8}\), as in LargeFour. Write \(a\le b\le c\le z\) for the four prime log sizes and \(\sigma=a+b+c\). For the positive sign put \(K=L+s\), \(y=\sigma-K\in[0,h]\), and for the negative sign put \(K=L\), \(y=\sigma-K\in[0,s]\). The assertions here concern the support of the specified sign. We have \(a>s\) on the positive support and \(a+b>s\) on the negative support. By the singleton calculation in LargeFour §1,
\[
 \begin{aligned}
   w B_i^+ &\le \min\{y,a-s,a+b-2s-y\}_+,\\
   w B_i^- &\le \big(\min(a,s,a+b-s)-y\big)_+ .
 \end{aligned}                                                       \tag{2}
\]
For the additional positive constraint use \(L-s-c=a+b-2s-y\). When no singleton is below \(\delta=\sigma-L\), \(c\le L-\delta\), and for exactly one singleton \(c\le L-a\). With two singletons below \(\delta\) the only nonzero case gives \(wB_i^+=L-s-c\). For the negative sign \(c<L-s\), and \(wB_i^-\le w-(c-s)=a+b-s-y\). This also applies to the endpoints by taking the indicated positive parts.

A cell is an ordered pair of size intervals \(I=(a_0,a_1]\), \(J=(b_0,b_1]\) for \(a,b\), with \(I\) before \(J\) or equal to \(J\). Put \(g=a_1+b_1\), \(t=\max(0,a_0+2b_0-K)\). Then \(y\ge t\). For a positive cell set
\[
 f=\min(a_1-s,h),\quad G=g-2s,\qquad
 H(y)=\min(y,f,G-y)_+ .
\]
For a negative cell set \(f=\min(a_1,s,g-s)\) and \(H(y)=(f-y)_+\). Discard cells with \(f\le0\) or empty positive support of \(H\) above \(t\). In either case \(wB_i^\pm\le H(y)\le f\). The ordered-cell convention gives a factor \(\kappa=1/2\) when \(I=J\) and \(1\) otherwise.

## 2. Full profile in a cell

Use the four-prime count with ordered logarithmic slots \(u\in I,v\in J\), third prime above \(X^\eta\), last prime at least \(X^{.462}\). Keep the condition \(\sigma=K+y\) on the first three slots, with \(t\le y\le h\) or \(t\le y\le s\), respectively. Weight by \(\kappa H(y)/w\). There is no further ordering condition. If \(I=J\), the two orders of the small primes supply the necessary two copies for the actual distinct values, so the count majorizes the cell of \(B_i^\pm\).

This count has distribution (4) of LargeFour. Indeed \(0\le H\le f\), and for each level \(\ell\) the condition \(H(y)\ge\ell\) on the permitted range is an interval. Integrate its indicator over \(0<\ell\le f\) and apply precisely the same box proof, using the prime slot of size at least .462 for small conductors. Only two three-slot boundaries occur. The permitted range of \(H\) and the bound of 24 ordered factorizations fit the constants of that proof. The same observation applies to the unrestricted prime integral of LargeFour §4.

Write \(L_I=\log(a_1/a_0)\), \(L_J=\log(b_1/b_0)\). Subdivide the permitted \(y\) interval into pieces \([p,q]\). For each piece the last two logarithmic slots have product at least
\[
 D_{pq}=\min_{y\in\{p,q\}} (1-K-y)(K+y-g).
\]
In fact the two sizes are \(\xi-K-y\) and \(K+y-u-v\), with \(\xi\ge1\) and \(u+v\le g\). The lower product is concave in \(y\) so its minimum occurs at an endpoint. The resulting cost for the full profile in units of \(|J_i|/V\) is at most
\[
           M_{I,J}=\frac{\kappa L_I L_J}{w}\,
                 \sum_{[p,q]}\frac{\int_p^q H(y)\,dy}{D_{pq}}
                 +10^{-16}.                                          \tag{3}
\]
Here \(J_i\) denotes the interval of the whole form, not a size bin. The allowance more than covers the replacement errors of LargeFour §4.

## 3. Sieving the marked partner

For this cell write \(\lambda=.473-g\). Select two distinct prime divisors of the partner with log sizes in \(I,J\). Count once in increasing order. For each selection use the upper prefix sieve of LargeFour §2 on the partner with these two primes and \(W'\) omitted, level \(X^\lambda\) and threshold \(X^{\lambda/2}\). Multiply the sum by \(f/w\). This nonnegative expression majorizes the cell. In fact the actual third factor has log size \(\sigma-a-b\ge L-g>\lambda\), and the largest is at least as big.

The new modulus from the partner, including the selected primes, is at most \(X^{.473}\). With the two polynomial rows it costs at most \(X^{.498}\) before the fixed class, still within (4) of LargeFour. There are at most \(4^{\omega(q)}\) ways of marking the two selected primes of a given modulus \(q\), within the same absolute coefficient bound. Each selected prime is above \(X^\eta\), so in the complete main term the selections cost \(1/(p-1)\) apiece and do not overlap the polynomial. The remaining upper sieve is at parameter 2. Now \(F(2)=e^\gamma\), so the avoidance factor and the sieve factor in LargeFour §6 give the upper cost
\[
              U_{I,J}=\frac{\kappa L_I L_J f}{w}\,
                             \frac{2.000010}{\lambda}+10^{-16}         \tag{4}
\]
in units of \(M_2/(\rho V)\), including the two-blank row and tilt factors. Indeed \(X^\eta\) exceeds the entire polynomial support per coordinate, and omitting both selected primes changes the avoidance product by a relative factor below \(1+10^{-9}\). The sum of \(1/(p-1)\) over each size interval is at most its log ratio plus \(10^{-30}\), by the Mertens product estimate in LargeFour §6 or by partial summation as in §4 there. The minimum log ratio in the displayed mesh exceeds \(10^{-8}\), so those errors fit the factor 2.000010. The triangular cell retains the factor \(1/2\) since the two marked primes are distinct.

## 4. Pairing the actual cells

Let \(P,N\) be the sets of positive and negative cells respectively. The arithmetic transfer of LargeFour §5 applies to every ordered pair of distinct labels, one full profile and one sieved partner, and also to the reversed choice. Thus for either selection of signs \(E,F\in\{P,N\}\), the sum of the corresponding nonnegative pieces of the product has expectation at most
\[
     d^2\,C(E,F),\qquad
     C(E,F)=\sum_{e\in E,\,f\in F}\min(M_e U_f,U_e M_f).
\]
The \(10^{-16}\) allowances in each factor absorb the normalized discrepancy \(e^{-.2 V^{.1}}/d^2<10^{-40}\) per cell pair. No cancellation between profile-count errors is used.

[The integer calculation](paired.py) uses units of \(10^{-8}\) in log size and \(10^{-16}\) in costs. It rounds upper bounds up, using \(\log(1+x)\le x-x^2/2+x^3/3\) for \(x\ge0\). For each sign form bins above \(s\) at spacing .0005 ending at \((K+\max y)/2\), adding the edge \(s+h\). For the negative sign also start at \(\eta\) and advance by the smaller of the spacing and one twenty-fifth of the current edge, rounded down to whole units with a minimum of one. The finite bins suffice since \(2b<\sigma\). The \(y\) intervals use 12 uniform subdivisions rounded down in log units and intersected with \([t,\max y]\). The integral of \(H\) uses the piecewise quadratic primitive. For the positive sign \(G\ge2f\), and twice the primitive from zero is
\[
       y^2-(y-f)_+^2-(y-G+f)_+^2+(y-G)_+^2.
\]
For the negative sign use \(-(f-y)_+^2\). Integer cross multiplication orders cells by \(U/M\). When adding a later cell only the total \(U\) of earlier cells of the other list is needed, because their side gives the minimum. This also handles ties and two copies of the same list.

[The checked output](paired.log) gives \(C(P,P)<.054774,\ C(P,N)<.008093,\ C(N,N)<.004672\). Substituting in the signed kernel calculation of LargeFour §7 gives (1). A coarser mesh gives a weaker bound. The code checks the numerical inequalities, not the proofs of the character or sieve estimates. Reproduce from this directory with the verified worker.

    bash ../../../g41/wide.sh - 50000 12 < paired.py > paired.log
