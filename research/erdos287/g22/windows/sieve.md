# The external prime-pair estimate and its finite certificate

We use [Wankang Chen, aiXiv 2612.03514v2, Proposition 4.7](https://aixiv.online/html/2612.03514v2)
as an unconditional result from a preprint. The HTML is dated December 2026 and labels
the text Version 1.3. The citation is to that versioned aiXiv document. The argument
uses its Sections 3 and 4 and Appendix B. It does not require the template construction
or density claims later in that paper.

The replay in this directory checks the polynomial and the final numerical margin by
exact arithmetic. The analytic argument is a paper proof. The estimates below explain
where it applies and give details for steps that need care. Neither the program nor
the Lean files in this directory establish a theorem about the distribution of primes.

## What Proposition 4.7 supplies

Use natural logarithms. Suppose there are 63 distinct positive integers in increasing
order $c_i$ with $c_j-c_i\mid c_i$ for every $i<j$. Set
$K=\mathrm{lcm}_i c_i$, $A_i=K/c_i$, $w=10^{12}$, $H=\prod_{p\le w}p$,
$W=\mathrm{lcm}(\mathrm{rad}(K),H)$ and $N_0=8\,\mathrm{rad}(K)H$.
For a real $X>1$ put $V=\log X$ and $\ell_X=\log V$. Chen's (4.5) is

$$
\ell_X\ge10^{12},\qquad \max(8K,KW,W^2,N_0)<V^{1/10}.
$$

Then some integer $X<r\le1.0001X$ divisible by $W$ makes at least two of the
$A_i r+1$ prime. The two indices are unspecified. The statement applies pointwise
to each admissible tuple and window. No simultaneous choice of indices across
different windows follows.

For example, in the range used here let $\ell=\log\log U\ge10^{14}$.
If $\log K<0.027\ell$ and $\ell_X\ge\ell-1$, use $\log H<2\cdot10^{12}$
and $W\le KH$. The logarithm of the maximum above is at most
$2\log K+4\cdot10^{12}+\log 8<0.095\ell<0.1\ell_X$.
The geometric argument must supply the tuple and verify the bounds on $K$ and $X$.

## External analytic inputs checked against their statements

* [Akbary and Hambrook, Theorem 1.2](https://www.cs.uleth.ca/~akbary/EBVT-Final.pdf#page=2)
  bounds the sum over $q\le Q$ of $q/\phi(q)$ times the primitive character sum
  of $\max_{y\le x}|\psi(y,\chi)|$. For $x\ge4$ and $Q>0$ their upper bound is
  $c_0(\log x)^{7/2}(4x+2x^{1/2}Q^2+6x^{2/3}Q^{3/2}+5x^{5/6}Q)$
  with $c_0<50$. This is the explicit mean value inequality used in (4.1).
* [Broadbent, Kadiri, Lumley, Ng and Wilk, Theorem 1](https://arxiv.org/pdf/2002.11068v2#page=2)
  and [Table 15](https://arxiv.org/pdf/2002.11068v2#page=33) give the two bounds on
  $\vartheta(x)$ for $\log x\ge6000$. For exponent 5 the constant is
  $2.4856\cdot10^{-2}<1$. This suffices for Chen's (4.2) at both endpoints.
* [McCurley's 1984 result](https://www.sciencedirect.com/science/article/pii/0022314X84900891),
  also stated in [Bordignon, Theorem 1.1](https://arxiv.org/pdf/1809.05226v2#page=1),
  allows at most one zero of the product of all Dirichlet $L$-functions modulo $q$
  in the region
  $\Re s\ge1-1/(R_0\log\max(q,q|\Im s|,10))$ with $R_0=9.6459$.
  Such a zero is simple, real and comes from a real nonprincipal character.
  Even $R_0=10$ suffices for the estimates below.

For the exceptional zero, let $Q_0=V^{10^7}$ and $T_1=\exp(\sqrt V)$.
Any two primitive conductors at most $Q_0$ induce characters modulo their least
common multiple $q\le Q_0^2\le T_1^2$. The extra Euler factors are nonzero
near 1. Since $3R_0<100$, the rectangle $\Re s\ge1-1/(100\sqrt V)$,
$|\Im s|\le T_1$ contains at most one exceptional zero over all those conductors.
Chen's Lemmas 4.1 and 4.2 give $L(1,\chi)>2^{-35}f^{-2}$ for a real
primitive nonprincipal character of conductor $f$, and
$|L'(\sigma,\chi)|<32(1+\log(2f))^2$ on the relevant real segment for
$f\le N_0$. With (4.5) this excludes $f\le N_0$.

A primitive real character has square-free odd conductor part and 2-part
dividing 8. Indeed a character with values of order dividing two kills each
odd prime-power reduction kernel, of odd order. On the 2-part it kills all
squares, including every unit congruent to 1 modulo 8. Hence if an exceptional
conductor exists, some prime $P$ dividing it does not divide $W$ and is larger
than $w$. Otherwise put $P=1$. The sieve labels avoid all primes in $WP$.
The prescribed modulus for $r$ is still $W$. No assumption that a possible
exceptional zero is absent is needed.

## Details for reading Section 4

1. In Lemma 4.3 use the smoothed sum estimate on $[X,2Z_X]$ before taking
   the forward difference at $y\le Z_X=4KX$. The proof uses
   $\log(2Z_X)\le2V$ from (4.6), and the shifted-line decay only needs $y\ge X$.
2. In (4.10), multiplying the local factor $1+1/(p(p-1))$ by $1-p^{-2}$
   gives $1+p^{-3}$. Thus the positive series is at most
   $\zeta(2)\zeta(3)<2\zeta(2)<4$.
3. In Proposition 4.4, retain the factor $1/\phi(f)$ when summing the
   contribution of each primitive conductor $f\le Q_0$. For $q=fm$ one has
   $1/\phi(q)\le1/(\phi(f)\phi(m))$. There are at most $\phi(f)$ primitive
   characters of conductor $f$ and the sum over $m$ costs at most $2V$.
   Allowing both endpoints costs at most $4V Q_0 Z_X V^{-9\cdot10^7}$,
   within the displayed bound in that proof. Counting $Q_0^2$ characters
   without retaining this factor would give a weaker intermediate estimate.
4. In Lemma 4.6 take the local products for the diagonal and full measures
   over $p\le R=X^{249/1000}$ before working with finite total variation.
   The infinite diagonal product has infinite mass. Every nonconstant term
   from $p>R$ shifts at least one coordinate by more than 1, outside the
   support of $F(\mathbf x)F(\mathbf y)$. All shifts are nonnegative.
   Truncation leaves the integrals unchanged, gives the same one-coordinate
   distribution on $[0,1]$, and preserves the uniform perturbation bound.
   The density factor $1-1/P$ is interpreted as 1 for $P=1$.
5. In Proposition 4.7 the divisibility law implies
   $A_i-A_j=K/\mathrm{lcm}(c_i,c_j)$ for $i<j$. Thus outside $WP$
   the forms have distinct roots. Also $W_i=A_i W$ satisfies
   $W_i R^2\le X^{499/1000}$ since $KW<V^{1/10}<X^{1/1000}$.
   The notation for the zeroth moment and the prime moment of index 0
   overlaps in the paper. Keep the zeroth moment separate from all 63
   prime moments. Charge $10^{-8}$ of normalized error **per** prime
   moment in the final comparison. The exact lower bound minus upper
   bound is still greater than $9/10000$ as checked in `sieve.py`.
