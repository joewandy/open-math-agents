# Testing the stopped sum with compatible small residues

**The short estimates alone cannot bound the stopped sum.** On the stated paper inputs there are two laws for lists of integer values with all the following properties.

* Each label keeps its exact full weighted distribution. The actual eligibility pattern, every ineligible value and the polynomial weight $P^2$ are unchanged at every original argument.
* No prime divides two labels. For each prime $p\le(\log X)^{.05}$ other than the possible reservation, every resampled argument is congruent to the original argument modulo $p$. In particular the original affine identities hold modulo all these primes simultaneously.
* Both laws satisfy the full short-test inequality (1) of [Short](Short.md), including all coefficients allowed there. The second moment and selection bounds of [Partners](Partners.md) needed for its deletion comparison also hold.

Nevertheless the signed sum in (6) of [Crossing](Crossing.md) is below **.0022** in one law and above **.00876** in the other. The corresponding excesses are below .017 and above .0433. Thus bounding that sum by .00834 requires information beyond the properties listed here. This is a limitation of those inputs. **Neither law is a counterexample for the simultaneous integers.** The true progression requires the same argument over the integers, which is stronger even than the combined congruences above.

## 1. Conditional single-label distributions

Use $V=\log X$, $a=V^{.1}$ and $Y=X^{10^{-8}}$. Let $M$ be the product of primes in $(Z_{\rm wheel},V^{.05}]$ other than the reservation. Its logarithm is at most $4V^{.05}$ by the elementary prime sum in Removal. The wheel class is already fixed. Split the original weighted sample according to $z=n\bmod M$. For label $i$ call a cell good if
\[
                 \langle 1_{n\equiv z\bmod M}B_i\rangle\ge e^{-.115a}.
\]
If label $i$ is eligible in a good cell, use $W_{i,z}$ and $p_{i,z}$ from [Comparison](Comparison.md) computed **inside** the cell. In other cases freeze that label. The mass of arguments with an eligible label in a bad cell is at most $kM e^{-.115a}<e^{-.114a}$.

For good cells the bounds of [Fixed](Fixed.md) and [Marginal](Marginal.md) hold unchanged. Moreover
\[
        |p_{i,z}-p_i|\le e^{-.064a},\qquad
        p_{i,z}W_{i,z}[1_{q\mid u}]\le 2/q                             \tag{1}
\]
for squarefree $q\le X^{.4875}$ made up of primes above $Y$.

To see this, repeat the fixed-divisor proof with the additional congruence. A good cell is already a unit cell for $T_i$ at every prime of $M$. For a moving modulus $l$ replace $F_i l$ by $F_i [M,l]$, discarding incompatible assignments. This retains exponent below $.026$ because $l\le X^{.025}$. Dividing by $q$ still permutes the units. At the same union modulus all selections of the overlap with $M$ cost a further factor at most $\tau(M)$, absorbed by $e^{.001a}$. The number of choices of owner at each selected prime and all weights were already allowed in the proof of Fixed. Equivalently, use the larger divisor weight $\tau(m)^{16k}$ as in Short.

In the original bracket units the transferred mass multiplied by $q$ is therefore
\[
            L_{i,z}\ \overline{G_b(\xi-\log_X q)}+E,\qquad
                         |E|\le e^{-.18a}.
\]
All notation for the densities is as in Fixed (3). The common $L_{i,z}$ is the signed row sum with the new modulus and the common interval scale. It does not depend on $q$ or the slot rule $b$. The exponent follows by keeping $-.2a$ from Fixed (4) before multiplying by $\tau(M)$, the row prefactor and $10D_{\rm slope}X/(N_0 I^k)$, together less than $e^{.01a}$. For the increased divisor power use the same unweighted bound and Cauchy as in Short. The repeat bound there is more than sufficient at the shorter length by Fixed §2.

At $q=1$ and $b=1$, goodness and $B(\xi)\le10^8$ show that $L_{i,z}\ge e^{-.116a}$. Dividing by the true prime mass in the cell gives the same ratio bounds as Fixed. Dividing the prime by the eligible mass gives $p_{i,z}$ equal to the ratio of the same two continuous densities as for $p_i$, up to the errors in the display divided by at least $e^{-.115a}$. This proves the first part of (1). For the second part use $B(\xi-\log_X q)\le10^8$ and $B(\xi)$ within $10^{-8}$ of $B(1)$. In fact the numerator density differs from $B(1)$ by less than $10^{-8}$ too, by the nested interval argument in [Mask §3](Mask.md) since $\xi-\log_X q\ge.5125$. This gives the spare factor two.

## 2. Two draws in each cell

For the eligible labels in good cells perform respectively the product draw and the switched draw of [Comparison §§2–5](Comparison.md), using the cell distributions throughout. Treat other labels as frozen. The proof of zero short moments for the signed perturbation works separately for each such distribution by (1) and Fixed. Conditional on the original $n$ the two laws still agree on a product of short marks on the other labels times an arbitrary function of the label under test. Each individual label has the specified original conditional law. Integrating restores every original marginal exactly. The small congruences hold by construction.

The eligibility pattern still has its original distribution. Except on the exceptional mass bounded in §1, the conditional rate differs from $\lambda=\sum p_i B_i$ by at most $k e^{-.064a}$. Apply the quadratic upper envelope in Comparison §4 and the affine lower envelope in §5 to the cell rate. In the envelope comparisons replacing that rate by $\lambda$ costs less than $10^{-12}$ after summation, since both rates are at most $k$. On the exceptional mass one may use the absolute score bound $10^{12}k$ instead. The common score mean and prime mass are exact. In particular for the switched law a conservative lower bound before these negligible errors is
\[
       .999131-1.00001+.04428(.99999)-.000055>.04334 .
\]
The product law gives less than .017 with room to spare.

For two good eligible labels the conditional pair law is at most twice the product, even for the switched draw. Indeed, given all flags the unflagged laws depend affinely on $r-1$, with the absolute signed part at most the central law. The linear term has mean zero and $\mathbf E(r-1)^2\le1$. The flags themselves were drawn independently. This proves the bound after integrating. Thus
\[
 \mathcal E C^2\le t+2(1.00003)t^2+10^{-10}<24,\qquad
 \mathcal E Z^2\le .1581/t+2(.699)^2(1.00003)+10^{-10}<1.03 ,
\]
using $Z$ from Deletion and the absolute first moment of the composite scores in Marginal. The error covers bad cells and replacement of the cell rates. The same argument for the tiny score gaps in Crossing gives $\mathcal E G^2<10^{-55}$, using the good-cell gap integral below $10^{-65}$. The repetition and reservation estimates in that argument still apply, since ineligible labels and the mask have stayed fixed.

## 3. The short tests

Use a short polynomial $A$ on partners as in [Short](Short.md). Given the original argument, its mixed moment against $I_i-p_i B_i$ equals the product-law moment by §2. For a good eligible anchor the prime factor in that moment is $p_{i,z}-p_i$. For an ineligible one it is zero. For a bad eligible one it is at most one in magnitude.

Here is a uniform bound on the conditional absolute polynomial under the product law. Group the prime marks by label. For the product $q$ on each label use as majorant
\[
                        1_{q\mid T_j(n)}+2/q .
\]
The first term covers a frozen value and the second follows from (1) for a draw, since an eligible label cannot hit smaller primes. Call the resulting positive polynomial in the original marks $A^+$. Then
\[
                     \langle(A^+)^2\rangle < e^{.002a}.              \tag{2}
\]
For detail, expanding a square gives two sets of marks. At each prime charge the coefficient factors, choice of owner and choice of actual or reciprocal test by $(100k)^2$. The factor $k^6$ outside the product covers both coefficient prefactors. For a prime with only reciprocal tests retain one $1/p$. For a prime with an actual mark require its assigned root and discard extra reciprocals. Expand the two rows of $P$ as well, absorbing their choices by a further $(100k)^2$ per prime and $(1+V)^{2k}$ overall. Each prime of the union thus costs $1/p$ in the main term, either by an actual residue or by the reciprocal factor. The union product is at most $X^{.025+2(.474)}=X^{.973}$. Integer rounding errors over all the unions cost less than $X^{-.02}$ in bracket units since all selected primes exceed the wheel cutoff. The main sum is bounded by
\[
     k^6 (1+V)^{2k}\sum_{d\le X^{.973}}\tau(d)^{16k}/d,
\]
which gives (2) by Removal (4).

Apply (2), Cauchy, the bound on bad mass and (1). The absolute centered moment is at most
\[
     e^{.001a}\left(\sqrt m\,e^{-.064a}+e^{-.057a}\right)<e^{-.055a}.
\]
This includes the polynomial in (2) of Crossing, interpreted with distinct marked primes in each term. This step does not assert simultaneous residues above the specified common modulus.

## 4. Removing all collisions without losing marginals

Initially, a pair involving a drawn label might share a prime above $Y$. No other collision is possible, since eligible values avoid all smaller primes, ineligible values are frozen and the original roots are disjoint. For a good conditional label, the probability of a particular prime $p>Y$ dividing it is at most $X^{-.9\eta}$. Indeed the number of its possible integer values divisible by $p$ is at most $10D_{\rm slope}X/Y+1$. Use the pointwise bound $P^2<X^{10^{-40}}$ of Mask, divide by $N_0 I^k$ and allow the conditioning cost $e^{.115a}$. By the same argument, conditional only on the anchor cell and its eligibility, the probability that any specified other label is divisible by $p$ is at most $X^{-.9\eta}$, up to an inessential factor two. For a resampled other label this last bound also follows from its exact original marginal by dividing by the anchor event probability before using the unconditioned count. Each value has at most $100000100$ prime divisors above $Y$. By pair domination and a union bound, the original collision probability is below $X^{-.8\eta}$.

Process labels successively. For a given label $i$ work separately in each good cell where $B_i=1$, with the conditional joint law as a finite nonnegative matrix. The column is the value of $i$. The row records the original argument and all the other values. Forbid entries sharing a prime with any frozen label or any previously processed label. The column mass forbidden at any row is below $1/4$, by the preceding single-label bounds and the union bound. The row mass forbidden at any column is below $1/4$ by the same bounds. Those bounds continue to hold because the procedure preserves the full marginal at each label and preserves the original argument together with the mask. Frozen labels never change.

At a forbidden entry $(x,y)$ with positive mass, choose donor entries $(s,t)$ for which both $(x,t)$ and $(s,y)$ are allowed. Such donors have combined mass greater than $1/2$ by the two bounds. Move equal amounts out of $(x,y)$ and $(s,t)$ to those two allowed entries, up to the smaller available mass. Neither marginal changes. Continue until $(x,y)$ is empty. Each move either empties the target or exhausts a donor, and creates no forbidden entries. The total variation cost is at most twice the forbidden mass at the start of the step. Subsequent steps preserve the already repaired pairs because their joint values are part of the row.

If the accumulated change so far is $\epsilon$, the next step costs at most $2(X^{-.8\eta}+\epsilon)$ after averaging over cells. Thus the total change is below $3^k X^{-.8\eta}<X^{-.7\eta}$. The observed rate, mass, score and individual label marginals conditional on the residue cell and eligibility are exact after repair. Conditioning instead on the full original argument may give different laws. The term “score” here means the all-label average. The occupied average need not be unchanged, but its change is negligible.

Even the largest absolute short polynomial in §3 is bounded pointwise by
$k^3 3^{2kV/\log Z_{\rm wheel}}<X^{10^{-40}}$. Multiply by at most three per distinct prime occurrence over the labels, allowing collisions in this bound. Therefore after repair the centered inequality still holds with $e^{-.05a}$. The changes to all the ordinary moments used above are below $10^{-100}$ by the simpler bounds on counts and scores.

## 5. Consequence

The repaired product draw has $\Theta<.017$ and the repaired switched draw has $\Theta>.0433$. Their exact marginals give the common $m,t,\mu,N/H$ inputs. The second moments in §2 and the original mask give the .000216 estimate of Partners. Both draws have disjoint roots in the sense needed for the marked sets, and the crossing calculation now applies to the repaired values, including the three small corrections. Using (3) of Deletion, the corresponding stopped sums have bounds
\[
 \begin{aligned}
 \text{product:}\quad &(.017-.0107)/3.187+.000216+10^{-10}<.0022,\\
 \text{switched:}\quad &(.0433-.0146)/3.194-.000216-10^{-10}>.00876 .
 \end{aligned}
\]
[The arithmetic check](checks/compatible.py) evaluates the bounds and exercises the marginal-preserving repair on 720 finite matrices. [The log](checks/compatible.txt) records the result. The exact existence argument above uses finite mass moves, without a bound on the number of matrix entries.

The [residue diagnostic](Residues.md) on primes above $X^{\eta/2}$ lies outside the common congruence range. Small-modulus compatibility and absence of shared prime factors have not recovered the actual common argument. The result here leaves open a proof that uses the exact shift to control the signed terms at their first large product.

[The payment check](Separation.md) retains the second moment through repair. Even the law with excess above .0433 pays more than .1353 per hit.
