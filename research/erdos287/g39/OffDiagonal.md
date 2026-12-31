# Completing the second square

Use the [two-column notation](Columns.md) and the retained tuples with $n_1\ne n_2,\ (n_1,n_2)=1,\ \Delta\le E_{.07}$. The long variable has been extended, the short coefficients here are truncated. Fix $\Delta$ and its allocation to the two colors of the individual factors. Color agreement forces the same allocation in both columns. Strip it, and in this note call the remainders $ab_1$ and $r_2$. They are coprime to each other and to $\Delta$, since the original divisors are squarefree. These statements also cover $\Delta=1$. Denote

```math
t=(n_1-n_2)/s'\ne0,\quad K=N/S,\quad
 L=\Delta a b_1 r_2 s',\quad H=R^2 S/M,\quad s'=s_0q .
```

After stripping, lengths change by factors between $E_{.08}^{-1}$ and $E_{.08}$. Keep the former ideal lengths $A_1,E,R$ for $a,b_1,r_2$ respectively. Hold all the separated characters, color assignments and counts of slots fixed throughout.

## Signed identity

Modulo one, the class of the long variable divided by $L$ equals

```math
\frac{\mathfrak a}{L n_1}
 +\frac{\mathfrak a t\,\overline{\Delta a b_1 n_2}}{r_2 n_1}
 +\frac{(b'-\mathfrak a)\overline{(L/q)n_1}}q.                    \tag{12}
```

The middle inverse exists by the first column's unit tests, disjointness of the stripped remainders, the second column's unit tests and $(n_1,n_2)=1$. The last inverse exists by coprimality of the shared parts. To check the first two terms together, take $J$ representing that middle inverse. Multiplication by $L$ gives
$\mathfrak a(1+t s'\Delta a b_1 J)/n_1$.
The numerator in parentheses is a multiple of $n_1$, since after multiplying by $n_2$ it is $n_2+t s'=n_1$ modulo $r_2n_1$. Division is legitimate also modulo $r_2$ in the resulting identity, even if $n_1$ shares a factor with $r_2$. The first target follows by reducing the numerator modulo $s'\Delta a b_1$. At $\Delta$ both targets agree since $n_1=n_2\bmod s'\Delta$. The last term changes the target only at $q$, by the same correction for both columns.

Use Poisson in $m$, with $L$ here the modulus, $M_1$ the physical length. Cut the nonzero frequencies at $H_+=2x^{10^{-14}}H$ or earlier as in [Spectral](Spectral.md). The real phase from the first fraction after multiplication by $h$ has size at most $x^{10^{-12}}/(MN)$. Before this removal the absolute sum over frequencies and tuples divided by $R_*$ is at most $Hx^{10^{-12}}$. Indeed the two short variables have at most $8 N_1^2/s'$ choices given $s'$, the shared choices number at most $S$ times the truncated losses, and there are at most $16 R^2$ remaining divisor pairs up to splitting. Multiply by $M_1/L$, the frequency count and the fixed losses. Since

```math
\log_x H=(s+d+f)+(\nu-\theta+d+f)+2\theta-1<.22,
```

the removal costs less than $R_*x^{-1/2}$.

## Separate the free variables

For each fixed $q$ freeze $j=h\bar a\bmod q$, with the trivial class for $q=1$. Then the last exponential in (12) is independent of $a,h$. There is no extra correction at $\Delta$. Also $s_0=(n_1-n_2)/(qt)$ is determined by outside data. The factor $M_1/L$ separates exactly, and the transform separates by the log inversion of Spectral. After removing the outside weights, the only inner expression for

```math
c=n_1 r_2,\qquad z=n_2 b_1
```

is

```math
I_{q,t,j}(c,z)=
 \sum_{\substack{a,h,\ h=ja\bmod q\\(\Delta a z,c)=1}}
        \rho_q(a,h)\ e\left(\frac{\mathfrak a t h\,\overline{\Delta a z}}c\right).
                                                                    \tag{13}
```

The split of $\Delta$ is fixed and $(a,q\Delta)=1$ is retained in the coefficient. Check every restriction involving $a$. Its allowed slots, color, count and dyadic interval survive on their own. Disjointness from $b_1,s_0,q$ follows from colors. Disjointness from $r_2$ and the first short unit test at $a$ are exactly the added requirements in the inverse. No test $(a,n_2)=1$ is needed. All other factors of that inverse are units on the original record. In particular the coefficient in (13) is independent of $c,z$ and of the decomposition into their factors. The potentially many auxiliary labels multiply the same expression and can be bounded in absolute value outside.

## Project only after Cauchy

For fixed $t$ the short pair is congruent modulo $|t|$, with at most $4N_1^2/|t|+2N_1$ choices. The choice of $q$ then divides the nonzero $(n_1-n_2)/t$. Use the divisor bound of Spectral. Summing through $2N_1/S$ for $|t|$, multiplying by the $b_1,r_2$ counts and allowing $q$ choices for $j$ gives at most $QN^2 E R$ outer records up to small factors. For fixed $q,t,j,c,z$ the number of preimages is at most $\tau_2(c)\tau_2(z)$ after absorbing label choices and slot splittings. Use the true length rectangles for the products, split into bounded-ratio pieces when necessary. The cutoffs in (S) majorize the nonnegative squares. Thus if $\mathcal N$ denotes this sum of squares over all $q,t,j,c,z$ in the enlarged ranges and $R_1$ the nonzero term, Cauchy gives up to the losses below

```math
\frac{|R_1|^2}{R_*^2}
 \ \le\
 \frac{QN^2 E R}{(MN^2/S)^2}
          \left(\frac M{R^2 S}\right)^2\mathcal N
       =\frac{Q}{A_1 R^2 N^2}\mathcal N.                            \tag{14}
```

The initial divisor saving in the outer count does **not** remove $q$ from $\mathcal N$. In opening (13) the sum over $j$ imposes $q\mid\delta=ha'-h'a$ once, even at nonunit frequencies.

At $\delta=0$ use the proportional count of [Smooth](Smooth.md) with actual lengths. Pay for every $q$. The relative bound before the small factors is

```math
\frac{Q}{A_1 R^2 N^2}\ KQ\,(NR)(NE)\,A_1 H
                 =Q^2 K H/A_1=x^{2\beta-d+4\theta-1}.
```

At $\delta\ne0$ we obtain complete sums of (S) with

```math
(u,v',w,c,z)=(\Delta a a',1,\mathfrak a t\delta,n_1 r_2,n_2 b_1),
 \quad (U,V',T,C,D')=(A_1^2,1,K A_1 H,NR,NE)
```

on the ideal length scale. The joint inverse is exactly $(uz,c)=1$. For the squared coefficient norm count the first representations in $t,a,a',h,h'$ with $q\mid\delta$, paying $\tau_2(|\delta|)$ for that choice. At a fixed entry the factorizations of $u/\Delta$, the signed divisors $t\mid w$ and possible $q$ cost divisor powers. Apply Cauchy on these choices. Within each group the same frequency-line count of Smooth gives

```math
\|B\|_2^2\ \le\
 K H^2\left(A_1^2+\frac{H}{A_1}\sum_{a,a'\le2A_1}(a,a')\right)
 \ \le\ K A_1^2 H^2
```

up to the listed losses, using $H_+/A_1$ power small. The frequencies were never assumed coprime to either modulus.

## Payment and return to (6)

Write $\xi=s+d+f,\ \beta=\nu-\theta+d+f,\ h_*=\log_x H,\ t_*=\log_x(K A_1 H)$. For a live nonzero frequency $h_*\ge-.000001$. Both choices of (7) give

```math
d>.037,\quad h_*-d<-.037,\quad t_*<2d-.01,\quad
 \nu+d+f+d-(d+t_*)/2>.10 .
```

The dual length has exponent $d$, whereas the level has exponent $2d$. Thus (S) applies with $U>1,V'=1$ even after the enlargement, since the last inequality also verifies the lower argument threshold and all upper bounds are below $x^3$. The coefficient norm times the factor in (14) has exponent $p=\theta-d-2(d+f)-2\nu+(\nu-s-\theta)/2+d+h_*$. Adding **half** of each exponent in (S) gives, in order,

```math
E_1=2\theta+1.5d+(\xi+\beta)/2-1,\quad
 E_2=2.5\theta+d/2+\xi/2+\beta-1,\quad
 E_3=E_1+(t_*-3d)/2 .
```

Each is less than $-.000095$ and $2\beta-d+4\theta-1<-.002$. For .540 see [G39Costs.shared](lean/G39Costs.lean). For .553 see [G38Lengths.secondLengths and paidTerms](../g38/lean/G38Lengths.lean), using the actual middle bound $4(.553)/9+.000001$ and joint bound in Preparation. The margin on $E_2$ for .553 is greater than .0001005. The [independent rational check](ledger.py) also covers the rounded envelope in each case.

As in Smooth charge at most $10^{-8}$ added exponent in (14). Each displayed monomial uses fewer than 100 length or separation factors of added exponent at most $10^{-12}$, including the costs of (S). In addition to those counted in Smooth, the summation over intersections, allocations and the splits of physical ranges costs at most $E_{.09}$. All preimage multiplicities and line estimates use fewer than $10^6$ divisor or fixed factors bounded as in Spectral. This leaves $|R_1|/R_*<x^{-.00004}$ even after accumulating the separating costs.

Add the relative error $e^{-.5v^{.045}}$ of Columns, apply its first Cauchy multiplier $MS E_{.04}$, and take a square root. Since $MS R_*=x^2$, the result is at most $x e^{-.2v^{.045}}$ per separated box. The dyadic and Fourier costs in Preparation, the number $E_{.015}^{10}$ of product boxes, the at most $F$ classes and the coefficients of the convolution identity together cost less than $E_{.025}$. The Type I calculation has the power saving there plus smoothing and roughness errors. The earlier whole-sum errors, the two truncations, and the boundary strips in Preparation now give in total less than $x E_{.01}^{-1/4}$. In particular the boundary strip saving was never multiplied by the number of product boxes. This completes the proposed argument for (6).
