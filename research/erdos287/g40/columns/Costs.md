# G40 · Two ways of removing the auxiliary phase

This is an exploratory calculation for [the marked comparison](../../g39/marks/Distribution.md). Neither change to the square delivers the required saving. Work only at the level of powers of $x$, on the coprime part of the two columns, allowing all the earlier subpower losses. The letters $A,E$ are the lengths of $a,b_1$, the main target is $\mathfrak a$, and $R=AE$. Write $Q=x^\theta,\ N=x^\nu,\ M=x/N,\ S_0=x^s,\ A=x^d,\ E=x^f$. We compare the zero determinant payments from [the second Cauchy inequality](../../g39/OffDiagonal.md#project-only-after-cauchy). They alone already block these estimates.

## Two separate auxiliary moduli

Put the auxiliary weight inside the first square. Consider disjoint $q_1,q_2$ of size $Q$, with $q_1$ attached to $b_1$ and $q_2$ to the other main factor $r_2$ of size $R$. Set $\Delta=1$ for this test. Now

```math
t=(n_1-n_2)/s_0,\quad K=N/S_0,\quad H=R^2Q^2S_0/M,\quad
 c=n_1r_2,\quad z=n_2 b_1.
```

The main part of the phase after removal of the small real fraction is
$\mathfrak a t h\,\overline{a q_1 z}/(q_2 c)$. This follows by using the main target on both enlarged divisors and then changing it separately at the two auxiliary moduli. Both corrections are constant for fixed outside data and $j=h\bar a\bmod q_1q_2$. In particular, with $h=ja+q_1q_2 l$, the main phase modulo one becomes

```math
\mathfrak a t j\,\overline{q_1z}/(q_2c)
       +\mathfrak a t l\,\overline{az}/c .
```

Thus both moduli really leave the inner inverse. The first term is a rotation outside. In a difference the new determinant is $(ha'-h'a)/(q_1q_2)$.

The second Cauchy count is $Q^4N^2 ER$, from the two moduli and $q_1q_2$ choices of $j$. With first square scale $MN^2/S_0$ and Poisson factor $M/(R^2Q^2S_0)$, the prefactor is $1/(AR^2N^2)$. Opening the enlarged rectangle pays $Q^2$ moduli at determinant zero, since divisibility by $q_1q_2$ is automatic there. The $AH$ proportional count gives

```math
\frac{KQ^2(NR)(NE)AH}{AR^2N^2}=\frac{Q^2KH}{A}
      =x^{2\beta_u-d+4\theta-1},\qquad \beta_u=\nu+d+f .
```

Here the first bin can use $\nu$ before slack. Even giving this room, the coefficient of $\theta$ is still four. This test has no need to assume a bound for the intersections of the two auxiliary moduli.

## Keep one modulus and average its targets

Return to the original first square with $S=S_0Q,\ K=N/S,\ H=R^2 S/M$ and $\beta=\nu-\theta+d+f$. After Cauchy enlarge the nonnegative square over the allowed auxiliary targets to all units modulo $q$, leaving its outside norm unchanged. For the actual times actual term on the retained tuples of [the signed identity](../../g39/OffDiagonal.md#signed-identity), summing the last phase over these targets gives a rotation times the Ramanujan sum $c_q(h)$. On $q\mid h$ this is exactly $\varphi(q)$, with rotation one.

Take this branch separately. Write $h=q l$ and $t'=qt=(n_1-n_2)/s_0$. The frequency length falls to $H/Q$, the difference length grows to $QK$, and $q$ divides $t'$. There is no frozen residue. The record count $N^2ER$ follows as before by charging divisors of $t'$. The factor $\varphi(q)$ costs $Q$ before squaring, giving prefactor $Q^2/(AR^2N^2)$. Even merging moduli at a fixed $t'$, the rectangular proportional estimate costs

```math
\frac{Q^2}{AR^2N^2}(QK)(NR)(NE)A(H/Q)
     =\frac{Q^2KH}{A}=x^{2\beta-d+4\theta-1}.
```

The branch matters when $H$ exceeds $Q$. Moreover the earlier direct diagonal estimate now charges $QS/N$, which tightens the first bin. Thus no gain is available from this separation even before estimating the other Ramanujan terms.

## Decision

In the marked envelope $2\beta-d\le .92362$, so this same payment at $\theta=.027$ gives an upper exponent $+.03162$. For example the envelope allows $\beta=.578,d=.234$, giving $+.030$. This is a test of the sufficient inequalities only. It makes no assertion about sharpness or the existence of a particular marked tuple.

The missing step is a second moment bound that keeps the dependence of the auxiliary correction on the short pair and the two outer factors through completion, or obtains equivalent cancellation. At the indicated scale uniform use of the displayed diagonal envelope would need a saving exceeding $x^{.03162}$ in the squared bound. One would also have to control the nonzero determinants and the smooth case. Neither calculation supplies that step. Stop this line here.
