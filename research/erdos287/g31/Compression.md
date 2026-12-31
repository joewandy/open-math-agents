# How many bits are needed on a prime row?

Two estimates link reciprocal entropy with changed **positions**. The first keeps almost the full rational count using only linearly many positions in the log count. The second shows that changing very few positions cannot yield many signed differences, even when their locations are unrestricted within the row. Neither assertion follows just by bounding the number of attainable rational values. Both use the same recursion. Throughout this note take $0\le\alpha\le.37$, and write $I_x=(\alpha x,x]\cap\mathbb N_{>0}$, $c(x)=c_\alpha(x)$ as in [Precision](Precision.md).

## Compression and the price of a sparse change

Fix $0<\delta<1$. There are constants $C_\delta,t_\delta>0$ independent of $x,\alpha$ with the following properties.

* Some $A_x\subseteq I_x$ of size at most $C_\delta c(x)$ has log count of distinct rational subset sums at least $(1-\delta)c(x)$.
* For a signed rational sum $v=\sum_{i\in I_x}e_i/i,\ e_i\in\{-1,0,1\}$, let $s_x(v)$ be its **minimum** support size. Then

```math
f_t(x)=\log\sum_{v}\exp(-t s_x(v))\le\delta c(x),
                        \qquad t=t_\delta .                           \tag{C1}
```

In particular the number of different signed sums on at most $r$ sites is at most $\exp(\delta c(x)+t_\delta r)$. Each rational value occurs just once in the defining sum.

Here is a common proof. For large $x$ take $b=(\log x)/2$, split into rows $q I_{x/q}$ at primes $x/b<q\le x$, and call the sites outside them the remainder. As in [the moving-window count](../g23/threshold/README.md#rational-count-and-the-lower-cutoff), the product of the child counts is exact on these rows. For two equal sums clear by the product of row primes and the common multiple through $b$. At each row the absolute cleared inner difference is at most $4^b(1+\log b)<q$, so it vanishes. The remainder has common denominator of log $O(x/\log x)$, by counting first primes through $x/b$ and higher powers at cost $O(\sqrt x\log x)$. Its signed sums have magnitude at most $1+\log x$. Consequently, for a fixed constant $C$,

```math
\sum_q c(x/q)\le c(x)\le \sum_q c(x/q)+C x/\log x,\qquad
   f_t(x)\le\sum_q f_t(x/q)+C x/\log x.                              \tag{C2}
```

For the latter, take a minimal representation of each signed value. Its weight factors over the parts, each bounded by the corresponding maximal weight for that part's value. Distinct totals cannot have the same tuple of values. Bound the sum of the remainder weights by its number of signed values. This argument does not require injectivity of the signed combination rule.

For compression recursively keep the row children and discard the remainder when $x>X_1$, using every available site below this threshold. Let $d(x)$ be the loss in log count. Injectivity on the unsigned rows gives

```math
d(x)\le \sum_q d(x/q)+C x/\log x
```

above $X_1$. The number of sites kept is at most $C_\delta c(x)$ by the first inequality in (C2) and the finite-size bound at $x\le X_1$ (if nonempty the log count is at least $\log2$).

We justify that the errors in both recursions are small enough, including at unbounded depth. By the moving-window estimate $c(x)\log x/x\to\infty$ uniformly. This also follows by counting the row primes and, within a child of length $y$, the primes in $(y/2,y]$ with distinct subset sums. Choose a fixed $X>3$ so large that $\delta c(x)\ge 2x/\log x$ for $x\ge X$. Take $X_1>X$ so that for all $x>X_1$

```math
\sum_{q:\,X\le x/q<b}\frac{x/q}{\log(x/q)}
                        \ge (C+1)x/\log x.                         \tag{C3}
```

Indeed split $X\le x/q<b$ into full dyadic blocks $[u,2u)$ starting at $X$. Each contains $\gg x/(u\log x)$ row primes by prime counting, uniformly since $x/b\to\infty$. The sum of $1/\log(2u)$ over these blocks diverges.

Take $t_\delta$ large enough that $x\log(1+2e^{-t_\delta})\le\delta\log(2)/2$ through $X_1$. This upper bound for $f_t$ follows by summing over all signed vectors. For both $g=d$ and $g=f_t$ we now have $g(x)\le\delta c(x)$ through $X_1$, with the stronger bound $\delta c(x)-x/\log x$ for $X\le x\le X_1$. Induct on $\lfloor x\rfloor$ above $X_1$. The stronger bounds for children with $x/q\ge X$ pay the entire error plus $x/\log x$ by (C3). The other children use just $\delta c(x/q)$. This proves both claims. No effective size of these constants is suggested.

## Full coverage using only $O(L)$ switches per good prime

Use [the notation of the exact comparison](Exact.md). The set $\mathcal F$ can be chosen with the same bounds there so that for each $p\in\mathcal F$, some **fixed** set of $O(L)$ positions suffices to obtain all residues with the guards. Every other position can be fixed once, for example selected. The constants are absolute, with no explicit onset.

For $K=N/p\in[1.96T,K_0)$ put $a=\lfloor K/(1.96T)\rfloor,\ x=K/a$. Use just cofactors $aj$, $j\in I_x$, before protecting positions. Then $1.96T\le x<3.92T$, so $c_\alpha(x)=(x/T+o(1))L$ by [the moving-window count](../g23/threshold/README.md#rational-count-and-the-lower-cutoff). Scaling multiplies all labels by the same unit. Fix any other sites and subtract their contributions. An endpoint missing from the open interval is fixed separately.

We give the changes in the [G23 proof of full coverage](../g23/threshold/README.md#the-source-of-distinct-rational-sums). Its reserve, collision and Fourier estimates are paper inputs. Keep its entire prime rectangle $d r s$ with $d=\lfloor x/T\rfloor$, $20L<r\le23L,\ .038 T/L<s\le.041T/L$. This costs $O((L/\ell)T/L)=O(L)$ sites. Use the remaining prime rows from that proof, after discarding those meeting the reserve and those of inner height below $10^6$. The sum of their log counts $c(y)$, $y=x/q$, is $(1-o(1))c(x)$.

In each inner window retain the compression above with $\delta=10^{-5}$. Add the two sites of each of the disjoint independent pairs in the pair lemma. The number of pairs can be taken between $.051c(y)$ and $c(y)/\log2$, the latter by independence. Hence the total number of positions is $O(\sum_q c(y))+O(L)=O(L)$. The elementary digit inequality there only needs those pairs to be included. It applies to the retained set, with all its other retained sites treated as unpaired. Thus the two sources together have sum of log counts at least

```math
(1-10^{-5}+.051\log(3/2))(1-o(1))c(x)>2.0004 L .
```

Balancing loses $O(\log x)=o(L)$ between the sides. Both still have log count at least $1.0001L$. For each source the chosen digits decode individually to ordinary subsets, and the summed digits decode jointly. This ensures the product count across different row primes used in the balancing.

For uniformity choose a maximum-count subset of the indicated size budget, breaking ties lexicographically, using just the integer endpoints of the inner window. The pairs can similarly be fixed from the endpoints of the base interval, as in the cited proof. The compressed source for all the inner rows is determined by $\lfloor\alpha x\rfloor,\lfloor x\rfloor$ and the original split parameters since $\lfloor\alpha x/q\rfloor=\lfloor\lfloor\alpha x\rfloor/q\rfloor$. Choose the balancing and digit representatives deterministically before testing a modulus. Thus there are still only polynomially many sources in $L$.

In particular the collision bound for a source with $M'\ge e^{1.0001L}$ distinct rational values is unchanged. Summed over tested primes, $p\Pr(X=X'\bmod p)$ is bounded by $N^2/M'+O(N x/L)$, using the log height $O(x)$ of cleared rational differences. The unchanged reserve gives the nonzero frequency decay. With the same exception count $O(N e^{-Z_0/5})$, conditioning on the most likely digits at the deleted sites and translating the fixed contributions costs at most $3^{2s}$ in the collision bound after $s\le\lfloor Z_0/100\rfloor$ deletions. When a paired site is affected both members leave the pair and both corresponding digits are fixed. The reserve also tolerates those deletions. Thus [the two-source inversion](../g23/threshold/README.md#collisions-deletions-and-actual-subsets) still gives every residue. Discard these exceptional rows too when choosing $\mathcal F$. This leaves (E1) unchanged. The screen in [Exact](Exact.md) supplies the deletion budget for the guards. Fixing sites outside the compressed set needs no further deletions from it.

This strengthening only concerns the positions within each row. It does not by itself bound the changes in the final mass adjustment. [Distance](Distance.md) controls those changes separately.
