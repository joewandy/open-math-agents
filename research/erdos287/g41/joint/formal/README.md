# G41b cyclic triples in Lean

**Either of two lower bounds on composite scores would suffice for separation.** The proofs here are conditional. The signed estimates and the proposed lower bounds still need arithmetic proofs on the actual G41 integers.

## Sample and assumptions

Write $\langle q\rangle=\sum_n wP(n)^2q(n)$ and $m=\langle1\rangle$ on the original sample, with $w=1/(N_0 I^k)$. All labels and all scores at one node use the same argument $n$. Let $c_g$ count prime hits in group $g$, $C=\sum_g c_g$, $H=\langle C\rangle$ and $J=\langle\sum_g c_g^2\rangle$. Let $f_g=\sum_{i\in L_g} F(T_i(n))$, with $L_g$ the labels in group $g$.

The [signed test](../../direct/formal/SignedTest.lean) assumes $A=1$ and $F=0$ on primes and $0\le F\le\max(A,0)$ everywhere. Its numerical inputs, collected in `Signed.Estimates`, are

$$
35.0834257\le T\le35.0834264,\quad m\le1.00001,\quad H\ge0.99999T,
$$
$$
\operatorname{off}(A)\le3.95103 T^2/11,\qquad
\operatorname{off}(\max(-A,0))\le0.179023 T^2/11.
$$

Here $\operatorname{off}(A)$ weights each label's signed score by the number of other prime labels in its group. Since $F$ vanishes at primes, $\operatorname{off}(F)=\langle\sum_g c_g f_g\rangle$. The [existing signed comparison](../../direct/formal/Composite.lean) gives $J+\operatorname{off}(F)\le14.17254H$.

## Consequences of failure

If separation fails, all prime hits at each argument fit into some cyclic triple $R_n=\{r_n,r_n+1,r_n+2\}$ modulo 11. The start may depend on the argument. [Joint.lean](Joint.lean) proves for any such choice

$$
\left\langle \sum_{g\in R_n}\big((13-c_g)^2+c_g f_g\big)\right\rangle
 =507m-26H+J+\operatorname{off}(F)
 \le507m-11.82746H
 <92.06049m.
$$

Each triple has three terms even when a group is empty. The upper bound applies to the weighted sum. Individual arguments can have larger costs.

[JointWitness.lean](JointWitness.lean) finds one argument with positive weight and cost below $92.06049$. Its three groups each have at least four prime hits, the total count is at least 23, all other groups are empty of primes, and the three composite scores sum to less than $8.5$. Indeed, a count at most three costs at least 100. The tangent $(13-c)^2\ge105-10c$ makes a total of at most 22 cost at least 95. The score restriction follows from the second clipping inequality below.

## Two lower bounds to investigate

Write $R_r$ for the triple starting at $r$ and take each minimum over all eleven starts at the same $n$. Set

$$
L_6=\left\langle\min_r\sum_{g\in R_r}\min(f_g,6)\right\rangle,\qquad
L_{8.5}=\left\langle\min_r\min\left(\sum_{g\in R_r} f_g,8.5\right)\right\rangle.
$$

For $x=\min(f,t)$ and $c,f,t\ge0$ the identity
$$
(13-c)^2+cf-(13-t/4)x
 =(13-c-x/2)^2+x(t-x)/4+c(f-x)
$$
gives a nonnegative difference. Clipping a sum of nonnegative scores at $t$ gives at most the sum of the separately clipped scores. Under failure, $11.5L_6$ and $10.875L_{8.5}$ are each at most the same exact weighted cost above. This gives the following alternatives.

| Remaining lower bound | Implied by the round target |
|---|---|
| $L_6\ge8.00526m$ | $L_6\ge8.01m$ |
| $L_{8.5}\ge8.46534m$ | $L_{8.5}\ge8.48m$ |

[JointGap.lean](JointGap.lean) takes $F=F_{23}$ from [PairProduct.lean](../../pair/formal/PairProduct.lean). It equals $\max(A,0)$ on squarefree integers with two or three prime factors and $\log p>(4/65)\log X$ for each factor. It is zero elsewhere. `Six` and `EightHalf` keep the given signed function $A$ as a parameter. Their expressions use neither the prime hit count nor the unknown covering triple. The proof of `gap` gives the original omitted pair and safety conclusion at $M\ge\mathrm{cut}$ assuming either lower bound, $A=1$ on primes and the signed estimates. It requires no long-polynomial moments, composite mass or pair estimate. It makes no conditional independence assumption.

## Verification

Run `bash g41/joint/formal/check.sh` from the research root. The script builds the source closure in an empty temporary directory inside the pinned, offline non-root Lean worker. It checks the original manifest, prints input hashes and treats warnings in the extension modules as errors. [JointAudit.lean](JointAudit.lean) checks the dependencies of the test expressions and conditional theorems. It rejects unsupported axioms, earlier analytic shortcuts and the long-moment and pair routes. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The audit inspects the declaration graph after compilation. It does not replay all imported Mathlib proofs. See [checked.txt](checked.txt) for the build and audit output.
