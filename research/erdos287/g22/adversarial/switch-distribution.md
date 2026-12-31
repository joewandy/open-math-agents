# Distribution estimates for the switched pair count

These are paper arguments for [the switched bound](switch.md). Use [the two-factor proof](../local/distribution.md), including its input [X. Peng, v1, §§5, A–B](https://hexagonmath.org/pdf/2612.00039v1#page=10). We need a change of parameters in its estimate for primes and a second estimate for a product with a distinguished prime factor. Both use the analytic inputs in those references including [the zero-free region and (6)](https://hexagonmath.org/pdf/2612.00039v1#page=9). The finite exponent verification covers neither the analytic estimates nor their adaptation to these products.

## Common parameters

Use the notation of the two-factor proof and set

```math
k=26\cdot 2^{800000},\qquad J=800005,\qquad
 b=.538,\quad 0\le\theta\le.00224,\qquad \tau_* = 5\cdot 10^{-11}.
```

Take $v=\log x\ge 2^{8000Jk^2}$, $2\le F$ with $\log F\le2^{k^{1.6}}$, the fixed reduced class $c\bmod F$, rational roots, labels and weights of [estimate (D)](../local/distribution.md#estimate-used). The auxiliary moduli are now bounded by $x^{.00224}$ and the main factorization level is now $x^b$. Keep its notation $Q=x^\theta$, $t$ on scale $x^\xi$. Then (D) still holds.

Here are the changes to its proof. On $.5-\theta-\tau_*\le\xi\le b$ use

```math
d=b-\xi,\qquad \sigma=.29547+3.501\theta-.36d,\qquad
 \alpha_D=.0761+d+6\theta .
```

We have $\sigma>.28,\ .076\le\alpha_D<.13$, and

```math
j\sigma+(7-2j)\alpha_D\le .9995,\qquad j=0,1,2,3.
```

Thus grouping still applies. With exactly the capacity choices there, the bounds for the rows of [the exponent table](../local/distribution.md#1-grouping-the-variables-and-splitting-the-main-modulus) in order become

```math
-\tau_*/2,\quad -.022,\quad -.012,\quad -.00008,\quad -.035,\quad
-.000049,\quad -.0065,\quad -.035,\quad -.048,\quad -.076,\quad -.000099.
```

The last row has two entries. Switch.lean proves these and all the extra inequalities below the table with their original constants. The bounds on $QRS'$ and $usU_1$ used on [pp. 15–17](https://hexagonmath.org/pdf/2612.00039v1#page=15) follow from $b+\theta\le.54024$, even with the small factors or a factor $u\le\exp(v^{1/16})$. In particular $usU_1<x^{.56}$ in the mixed term. The long scale in Type II still exceeds $x^{.74}$. The lower bound on $\nu$ still implies $x^{\nu/8}/2>x^{1/128}$. The cutoff, frequency and exceptional-spectrum checks therefore use the same margins after their indicated roots and perturbations.

For [the accounting](../local/distribution.md#2-accounting-for-the-starting-scale) use $H=100(10^{18}+20+J)$, $b'=\lceil4/(\tau_*/20)\rceil+1$ unchanged in form. In particular $10^6 b'(k+3)H<k^{1.1}$ and $10^6(k+3)H k^{-1.2}<10^{-25}$ since $\log k>554400$. Both (D1) and (D2) follow word for word. The two-column and one-column estimates, the small-modulus proof for primes, and the remaining bounds there thus apply to these parameters. This proves the asserted use of (D) for primes, subject to the same paper dependencies.

## A product with one prime variable

Assume in addition every prime of $F$ is below $x^{.14}$. Let $x/2\le y<x$, let $I$ be any interval in $[x^{.143},x^{.227}]$, and let $|a_m|\le \tau(m)^2$ vanish unless every prime of $m$ is at least $x^{.14}$. These data are independent of the moduli and classes being summed. Write

```math
b_h=1_{y<h\le x}\sum_{\substack{pm=h,\ p\ {\rm prime}\\p\in I}} a_m,\qquad
 C=\sum_h b_h.
```

In (D), substitute $b_h$ for $\Lambda(h)$ and $C$ for $x$ in its main term. Thus the comparison for each tested class becomes $C/(\varphi(F)\varphi(qt))$. The same error $x\exp(-v^{1/100}/4)$ holds. We justify this estimate below. The roles of the two tested labels will be reversed in its application.

First dispose of the coprimality and fixed class in the comparison. The total multiplicity in absolute value at $h'=qt$ is at most $\tau(h')^{h_0}$ for $h_0=2\cdot10^{18}+100+J$, including the weights, labels and splittings. Consequently

```math
\sum_{q,u,t}\frac{|\gamma(q,u)\lambda_t|}{\varphi(qt)}
 \le \exp(v^{1/1000}).
```

Indeed $h'/\varphi(h')\le\tau(h')$, and summing $\tau(h')^{h_0+1}/h'$ uses (D1). Inserting a condition $P\mid qt$ for a specified prime gains $1/P$ with a further factor $2^{h_0+1}$. Each product $h$ in our sum has at most eight prime factors, all at least $x^{.14}$. Removing or reinstating $(h,qt)=1$ in either comparison therefore costs less than $x^{.87}$ in total, using $\sum|b_h|\le x(1+v)^6$. Every product is prime to $F$. For each $m$ with a nonempty interval of possible $p$, the difference between counting $p$ in the class $c\overline m\bmod F$ and its unrestricted count divided by $\varphi(F)$ is at most
$10^{12}(1+v)^2(x/m)^{31/32}$
by (6), removal of powers and partial summation. Since $x/m\ge x^{.143}$, the fixed-class change in the comparison costs at most $x^{.997}$ including the displayed reciprocal sum. The applicable comparison in a large block is now the class $h=c\bmod F$, restricted to $(h,qt)=1$, divided by $\varphi(qt)$. In a small block it is the unit sum modulo $Fqt$ divided by $\varphi(Fqt)$.

Partition $p,m$ into [the boxes on p. 12](https://hexagonmath.org/pdf/2612.00039v1#page=12), cutting the interval $I$ at its endpoints, with ratio $1+\exp(-v^{1/100})$. Products need only be considered above $x/2$. Omit boxes crossing either product endpoint. The one-column moment argument for (D) applies to the actual sum since the modulus conditions are identical and $|b_h|\le \tau(h)^3$. For the comparison use the reciprocal sum and the ordinary divisor moment. The two boundary bands therefore cost at most $4x\exp(-v^{1/100}/2)$. The number of boxes with all dyadic, class and separation costs is below $\exp(12v^{1/100})$, as before.

### Small complete moduli

For $\xi+\theta<.5-\tau_*$ the complete modulus $h'=Fqt$ is at most $H_1=x^{.5-\tau_*/2}$. For a retained box let $M,N$ denote the long and short scales, with $MN\le x$, $x^{.14}<N\le x^{.227}$, $x^{.77}<M<x^{.86}$. Take the maximum over reduced residue classes before grouping. The multiplicity per $h'$, including coefficients, is at most $x^{10^{-23}}$ by (D2). Character orthogonality leaves only nonprincipal characters, with their primitive conductors $r>1$, $h'=r\ell$.

For $r\le x^{.0001}$ the character sum over $p$ in the box with $(p,\ell)=1$ has absolute value at most

```math
10^{13}(1+v)^2 r N^{31/32}+2v .
```

Sum the progression bound (6) over the reduced classes modulo $r$ after removal of powers and partial summation. The main terms cancel by nonprincipality, and the extra divisibility exclusion costs at most $2v$ primes. Use $\sum_{\ell\le x}1/\varphi(\ell)\le(1+v)^2$ and $\varphi(r\ell)\ge\varphi(r)\varphi(\ell)$. The number of primitive characters of conductor $r$ is at most $\varphi(r)$, and the long coefficient has absolute sum at most $2M(2+v)^4$. The total for these conductors is less than $x^{.997}$.

For $R<r\le2R$, $R\ge x^{.0001}$, $R\le H_1$, fix $\ell$ and put both coprimality restrictions modulo $\ell$ into the coefficients. As in the last paragraph of [Peng Lemma 5.6](https://hexagonmath.org/pdf/2612.00039v1#page=16), Cauchy and the multiplicative large sieve give an upper bound

```math
\frac{\sqrt{(2M+4R^2)(2N+4R^2)}}{R\varphi(\ell)}
 \|a\|_2\|\mathbf 1_{\mathrm{prime}}\|_2
 \ \le\ \frac{20(2+v)^{16}}{\varphi(\ell)}
 \left(\frac{x}R+\sqrt{x}R+x^{.93}\right)
```

before the multiplicity above. The norms are over the box, using the ordinary fourth divisor moment in the long one. Summing over $\ell$ and at most $2v$ blocks of $r$, including multiplicity, costs at most $x^{1-\tau_*/3}$ per box. This calculation leaves a power saving large enough to include the box count.

### Large complete moduli

For $\xi+\theta\ge.5-\tau_*$ all remaining boxes are already Type II. The short exponent $\nu$ is in $[.14,.23]$ even with the box perturbation, hence between $\alpha_D$ and $1/4$. Split the two capacities using $Nx^{-\tau_*}$ for the short modulus capacity as in [the proof of (D)](../local/distribution.md#3-dependence-on-the-classes-and-conclusion). The long coefficient enters the first Cauchy inequality only via its norm. Its pointwise bound $\tau(m)^2$ is below the allowance there. The short coefficient before restricting to the fixed class is the indicator of primes in its interval. It satisfies all the roughness and divisor bounds used in [Lemmas 5.4–5.8](https://hexagonmath.org/pdf/2612.00039v1#page=15). In particular all its primes exceed $\exp(v^{1/4})$.

The character argument of Lemma 5.6 is the one place where the structure of this short coefficient matters. Use the preceding small-conductor prime bound up to $\exp(\sqrt v)$, with any extra coprimality divisor at most $x$. It is below $N\exp(-.003v)$ because $N>x^{.14}$. The small-conductor contribution in (15) is therefore below $N^2\exp(-.002v)$ by the same reciprocal sum. Above $\exp(\sqrt v)$ use the remainder of Lemma 5.6 unchanged, with its smaller cutoff for the complete ratio modulus and its two lengths now both $N$. This proves the ratio estimate with the required bound $N^2\exp(-\sqrt v/2)$. It also supplies the restoration of the second short class modulo $F$ on p. 17, since $F<\exp(\sqrt v)$. The fixed class is initially imposed on the first short variable and on the ratio, exactly as there.

The zero frequencies, the compatible-class count, the nonzero Type II frequencies and the loss accounting are consequently those for (D) with the exponents above. The resulting error per normalized convolution is $x\exp(-v^{1/16}/40)$. The absolute sum of the outer scalars is at most one for each box. Summing, the Type II errors, small-modulus errors, boundary bands and comparison changes all fit $x\exp(-v^{1/100}/4)$ as asserted. No estimate for simultaneous primality is invoked in the product calculation.
