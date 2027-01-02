# What short divisor observations can distinguish

**Conditional comparison of two laws on integer values.** In one law the excess is below $0.017$. In the other it exceeds $0.043$. Each label has its actual weighted distribution in both. Their expectations agree on all the short tests specified below. The argument uses [fixed-divisor counting](Fixed.md), [the eligible label count](Mask.md) and [the marginal calculation](Marginal.md), which require mathematical review. Neither construction is a counterexample to the G41 inequality. Each resampled value belongs to its original progression and can come from a different argument than its neighbours.

Use the [score](../credit/Score.md) without clipping, the original progression, the common reservation and the short weight $P^2$. A bracket denotes the original weighted sum, $m=\langle1\rangle$, $H$ is the weighted prime count, $t=H/11\in[3.187,3.194]$, and
\[
 {\cal E}B=\frac1{11}\Big\langle\sum_g B_g\Big\rangle .
\]
Take the conditional expectation of any random change inside this expression. Its total mass is $m$. Within a group write $C$ for the number of primes, $Y$ for the sum of scores and $V_0=1_{C=0}$. In both laws, as in the original,
\[
 \Theta={\cal E}[(1-V_0)(Y/t-1)]
       =\mu-m+{\cal E}[V_0(1-Y/t)],\qquad
 \mu=\langle\sum_i f(T_i)\rangle/H .
\]
We use $.999131\le\mu\le.999132$.

## 1. What changes

A label is eligible if its value is squarefree and every prime factor exceeds $X^\eta$, $\eta=10^{-8}$. Every prime and every nonzero score is eligible. At the original argument $n$ freeze all ineligible labels and the set of eligible indices. All divisibility data through $X^\eta$ remain unchanged, including all indicators in $P$. Thus evaluating $P^2$ on the new vector gives the original weight point by point.

Let $W_i$ be the original weighted measure of the eligible values of label $i$ divided by the original weighted mass of its primes. Put $p_i=1/W_i(1)$, where $W_i(1)$ means the total mass. Thus $W_i(\mathrm{prime})=1$ and $p_iW_i$ is the original conditional law given eligibility. By [the one-label estimate](Fixed.md), $p_i\le2.1\cdot10^{-8}$. Put
\[
 \lambda=\sum_{i\ \mathrm{eligible\ in\ the\ group}}p_i,\qquad {\cal E}\lambda=t.
\]

In the **product law** independently resample each eligible integer from $p_i W_i$. In the **second law** couple the replacements in a group as in §3. For each original $n$, both give each eligible label conditional distribution $p_i W_i$. Integrating over all $n$ restores its full original distribution since the mass of eligible arguments times this law is exactly the eligible part of the marginal. This preserves $H,\mu$ and the negative score cost.

For every fixed original $n$, the two constructions will have the same expectation of every product of the following kind.

* On one label use an arbitrary function of its replacement integer.
* On each other label use any linear combination of indicators $1_{q\mid T_i}$ with $q\le X^\beta$, $\beta=.4875$. Multiple divisibilities at one label count as a single one at their least common multiple.

Coefficients may depend on the frozen data. The conclusion covers products of marks for which the product of the within-label least common multiples is at most $X^{.975}$ across labels, since at most one label can then exceed $X^\beta$. An arbitrary nonlinear function of all the answers could involve products with much larger support. The agreement is **between the two constructions**. We make no claim that every mixed moment of the original sample agrees with either construction.

## 2. A signed change with exactly zero short moments

Write $A=(15/42,41/84]$. On an eligible integer $u$, let $a(u)$ count prime factors with $\log_X p\in A$. Put
\[
     G(u)=(-1)^{\omega(u)+1}(1-a(u)).
\]
There can be at most two such primes since $3(15/42)>1+.000001/k$. Thus $|G|\le1$ and $G=1$ at primes. For every squarefree $q\le X^\beta$ with prime factors above $X^\eta$, including $1$, we need
\[
 |e_i(q)|=\left|\int 1_{q\mid u}G(u)\,dW_i\right|\le 10^{-45}/q,\qquad
 W_i\{u=q p,\ p\ \mathrm{prime}\}\ge .99/q.                 \tag{1}
\]
These are estimates for a single actual label before changing the law. See [the transfer](Fixed.md) and §2a below. If the analytic inputs are left open, take (1) as an explicit hypothesis.

Let $R_{i,q}$ be $W_i$ conditioned on the event in the second part of (1). On this event $p\ge X^{1-\beta}>X^\beta$. The events for different $q$ are disjoint, since two primes of size at least $X^{1-\beta}$ would exceed the whole value. Every short divisor of $u$ is a divisor of $q$ here.

Form the signed measure
\[
 L_i=G W_i-\sum_q b_i(q)R_{i,q},\qquad
 b_i(q)=\sum_{q\mid r}\mu_{\rm Mob}(r/q)e_i(r).
\]
Only the specified divisors occur, a family closed under taking divisors. Summing $b_i(q)$ over multiples of $d$ gives $e_i(d)$ by Möbius inversion. Thus $L_i$ has zero mass on every short test, including the constant. Divisors outside this family with $d\le X^\beta$ are excluded by eligibility.

The correction has density in absolute value at most $10^{-35}$ relative to $W_i$. Indeed
\[
 q |b_i(q)|\le10^{-45}\prod_{X^\eta<p\le X^\beta}(1+1/p)<10^{-45}e^{19}
\]
by the reciprocal prime estimate in [Removal](../alternate/reserve/Removal.md). Use (1) and disjointness.

### 2a. The parity cancellation in (1)

Here is the continuous identity underlying the first estimate. At remaining log size $v$ put
\[
 L(v)=\sum_{\ell\ge1}\frac{(-1)^{\ell+1}}{\ell!}
       \int_{\sum x_j=v,\ x_j>\eta}\frac{dx_1\cdots dx_{\ell-1}}{\prod x_j}.
\]
One slot contributes $1/v$ for $v>\eta$. This is a finite sum for bounded $v$. Multiplication by $\sum x_j=v$ and elimination of the cancelled slot give
\[
 vL(v)=1-\int_\eta^{v-\eta}L(s)\,ds\qquad(v>\eta)
\]
with an empty integral taken as zero. Hence $vL(v)=\rho(v/\eta-1)$, where $\rho=1$ on $[0,1]$ and $y\rho'(y)=-\rho(y-1)$ beyond one. Integrating the derivative of $y\rho(y)$ gives
$y\rho(y)=\int_{y-1}^y\rho(u)du$. A first zero is impossible by that identity. Thus $\rho$ is nonincreasing and $\rho(y)\le1/\lfloor y\rfloor!$ by iteration.

At fixed $q$ remove its primes from the slots and take $v=\log_X(T_i/q)\ge1-\beta$. The signed density, up to the sign from $q$, equals
\[
 (1-a(q))L(v)+\int_A L(v-x)\,dx/x .
\]
The sign of the integral comes from removing the marked slot. The single remaining slot cannot itself lie in $A$. All arguments exceed $.024$, so both terms together have absolute value below $10^{-100}$. This only bounds the integral. The uniform arithmetic comparison before inversion is essential.

## 3. Choosing the dependence without changing the observations

Take $\epsilon=10^{-8}$, $\Delta_i=(1-\epsilon)L_i$ and let
\[
 \sigma_i=(1-\epsilon)1_{\{a=1,\ f\ge4/25\}}W_i .
\]
Call values drawn from this submeasure revealed. It has no prime mass. On its support $G=0$. Everywhere,
\[
  |\Delta_i|\le W_i-\sigma_i.
\]
This follows from the density error of §2 both where $G=0$ and where $|G|=1$.

At each group, flag the eligible labels independently with probabilities $p_i s_i$, where $s_i=\sigma_i(1)$. At flagged labels draw independently from $\sigma_i/s_i$; a flag with zero probability can be ignored. Let $j$ be the number of flags. Choose one random number $r\in[0,2]$ for the group as follows.

* If $\lambda>5$ or $j\ge5$, set $r=1$.
* Otherwise take $b_j$ from $(0,0,1/8,1/2,3/4)$ in order starting with $j=0$. Use $r=b_j$ with probability $1/(2-b_j)$ and $r=2$ with probability $(1-b_j)/(2-b_j)$.

Independently at the remaining eligible labels conditional on this choice, use the law
\[
 \frac{p_i}{1-p_i s_i}\left(W_i-\sigma_i+(r-1)\Delta_i\right).            \tag{2}
\]
The domination and zero mass of $\Delta_i$ give nonnegativity and normalization. Use independent choices between groups. The mean of $r$ conditional on every collection of flags is one, so this law averaged over $r$ is the same as using $r=1$. Taking $r=1$ throughout recovers the product law.

For a product as specified in §1, condition on the flags. Every short factor integrated against (2) is constant in $r$. At most one other factor remains, and it is affine in $r$. Averaging therefore gives the same answer as the product law. This is exact even though the emptiness of a group is a nonlinear observation.

## 4. The product law

Write $b_i'=\int f\,dW_i$. The [single-label calculation](Marginal.md) gives $|b_i'-.999131759|\le10^{-7}$. Since $1/3$ is paid at primes,
\[
 \mathbb E_{\otimes}[V_0(1-Y/t)\mid n,g]
  =\prod_i(1-p_i)
      \left(1-\frac1t\sum_i\frac{p_i(b_i'-1/3)}{1-p_i}\right)
  \le e^{-\lambda}(1-.6657\lambda/t)_+ .
\]
Products and sums here are over eligible labels in this group. For $x\ge0$ the right hand side at $x$ is at most
\[
 .015+c(t-x)+(x-t)^2,\qquad c=e^{-t}(1-.6657+.6657/t)\in(0,.03).
\]
Before taking the positive part the second derivative is bounded above by $1+2(.6657)/t<2$. Use Taylor at $t$ and $e^{-t}<.042$. The quadratic is positive globally.

By [the mask estimate](Mask.md), $.9998\le m\le1.00001$ and $\mathcal E(\lambda-t)^2\le.00021t^2<.00215$. Thus the group average of the linear term is at most $.00002$. This gives
\[
 \Theta_\otimes\le .999132-m+.015m+.00002+.00215 <.017 .
\]

## 5. The second law

For fixed $n,g$ use
\[
 q_i=\int f\,d\sigma_i,\qquad v_i=\int f\,d\Delta_i,\qquad
 h_i(r)=1+(r-1)\Delta_i(\mathrm{prime}).
\]
Here $h_i(r)$ is a local function of $r$, unrelated to the shifts. The quantities $s_i,q_i,b_i',v_i,\Delta_i(\mathrm{prime})$ are within $10^{-7}$ of
\[
 s=.754551547,\quad q=.226871053,\quad u=.999131759,\quad
 v=.031168455,\quad 1
\]
respectively by [the marginal estimates](Marginal.md), the scaling $1-\epsilon$, and §2.

First hold $r$ fixed, ignoring its subsequent choice by the flag count. At each eligible label the two mutually exclusive categories flag and prime have probabilities $p_i s_i$ and $p_i h_i(r)$. Let $P_j$ denote the probability of exactly $j$ flags and no primes. Use $P_j^{(-i)}$ if label $i$ is omitted, and put $P_{-1}=0$. The contribution to the expected empty-group term on this event is exactly
\[
 P_j-\frac1t\sum_i p_i\left[q_iP_{j-1}^{(-i)}
       +(b_i'-q_i+(r-1)v_i-h_i(r)/3)P_j^{(-i)}\right].       \tag{3}
\]
This separates a flagged score from an unflagged nonprime score at the omitted label. The formula is for the contribution including the event probability.

For $0\le\lambda\le5$, replace the two category counts by independent Poisson counts of means $s\lambda$ and $r\lambda$ for the purpose of **bounding this construction**. The resulting expression is
\[
 F_j(r)= e^{-(s+r)\lambda}\frac{(s\lambda)^j}{j!}
  \left[1-\frac{j q}{s t}
         -\frac{\lambda}{t}(u-q+(r-1)v-r/3)\right].
\]
Ignoring flags altogether at $r=1$ gives $F_*=e^{-\lambda}(1-\lambda(u-1/3)/t)$.

Here are finite error bounds. One two-category trial with total probability $z$ differs in total variation from two independent Poisson counts with the same means by at most $z^2$. Indeed given exactly one arrival its category has the same proportions, and the excess of the Bernoulli law at one arrival is $z(1-e^{-z})$. Sum over trials by coupling. Changing Poisson means costs at most their sum of absolute changes by coupling with extra arrivals.

Since $z_i\le3p_i$, allowing also for one omitted trial gives a probability error at most
\[
 d=5\cdot9(2.1\cdot10^{-8})+10\cdot10^{-7}+3(2.1\cdot10^{-8}).
\]
The sum of the absolute values of the two score coefficients in (3) is below two, and their total replacement error is below $5\cdot10^{-7}$. This costs at most $d(1+10/3)+(25/3)10^{-7}$ per contribution, also valid for $F_*$.

Start with the product law, subtract the old terms for $0\le j\le4$ and add the convex combinations for the same five events. The flag law does not depend on $r$. The expected empty-group term in the second law differs by less than $.00012$ from
\[
 F(\lambda,t)=F_*+\sum_{j=0}^4
 \left(\frac{F_j(b_j)+(1-b_j)F_j(2)}{2-b_j}-F_j(1)\right).
\]
There are at most eleven times the preceding per-contribution error.

The [directed calculation](checks/envelope.py) proves
\[
 F(\lambda,t)\ge.0444+.085(t-\lambda)
 \qquad(0\le\lambda\le5,\ 3.187\le t\le3.194).
\]
After multiplying the difference by $t$, the resulting function is concave in $t$, so only the two endpoints matter. Replace each exponential by its degree-72 Taylor polynomial at zero. All arguments have magnitude at most 14 and are nonpositive. The total error after multiplying by $t$ is bounded by $11\cdot20\cdot60\cdot14^{73}/73!$, using $s\lambda<4$. Subtract this bound. For the polynomial in $\lambda/5$ the checker converts monomials to the Bernstein basis, then bisects by averaging adjacent coefficients. Positive coefficients on every subinterval certify positivity everywhere. The [record](checks/envelope.txt) gives the subdivision counts and minimum certified margins.

For $\lambda>5$ the product rule of §4 is in force. Its contribution is at least $-e^{-\lambda}\lambda/t>-.02$, since $(b_i'-1/3)/(1-p_i)<1$, which suffices for the same affine lower bound. Thus the empty-group term is at least $.04428+.085(t-\lambda)$ in both ranges. Use $\mathcal E\lambda=t$ to get
\[
 \Theta_{\rm second}\ge\mu-m+.04428m+.085t(m-1)>.043 .
\]
Even the worst linear correction on $.9998\le m\le1.00001$ is greater than $-.000055$. Research Workspace [checked the final comparisons](rw/integer.rw) against the [explicit bounds](rw/integer.json). The earlier pilot [resample](rw/resample.json) used an insufficient allowance of $.000003$ for this correction and is superseded.

## 6. Consequence for the original question

Both laws use the actual integer supports and retain the original marginal of each label, the entire mask, the short polynomial and its square. Yet the gap between their excesses exceeds $.026$. This rules out getting a unique answer from those preserved observations, even if all individual values are known in distribution. It does not rule out inequalities that exploit the particular **values** of further simultaneous observations in the original sample.

For the real excess, a sufficient estimate is that the actual empty-group contribution exceeds its product-law counterpart by at most $.025$. This comparison has no proof here. The second law shows why deriving it solely by resampling individual factors would be unsafe. It removes the simultaneous identities $c_iT_i-c_jT_j=h_i-h_j$ after the changes. Even a pair of values with a common large prime factor may then occur. No assertion about a specific G41 argument follows from the second law.
