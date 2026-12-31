# Exactly which phase survives the square

[Moving](../assign/Moving.md#the-two-choices-in-the-remaining-square) needs (10) even if the two residues on the intersection differ and the two inner products have nontrivial common factors. [G41Projection](G41Projection.lean) proves the rational identity modulo one from the two short-variable congruences and the indicated exterior data. It also proves that a sum over a common residue counts every compatible pair of frequencies once.

## What the code starts with

Use $n=n_1,\ m=n_2,\ s=s_0$ and $\alpha$ as in Moving. For $a=a_1a_2,\ D_0=d_1d_2$, put

```math
S=sq,\quad P=q\Delta d_1,\quad R=P d_2,\quad Y=s b_1 b_2,\quad
 c=n b_2,\quad z=m b_1,\quad L=YaR.
```

The integer $x$ in a row is the long-variable residue, with $h$ its signed frequency. The unprimed and primed rows have their own $a_1,a_2,x,h$. The other variables above, except $a,L$, are exterior data. In particular $d_1,d_2$ may differ from each other and are fixed for this square. The pair in the subsequent trace can have **different** such products.

The main targets are $nx\equiv\alpha\bmod s b_1a_1$ and $mx\equiv\alpha\bmod b_2a_2$. Combine the other targets on the first variable into $nx\equiv\beta\bmod P$ and use $mx\equiv\gamma\bmod d_2$. This groups the original three coprime moduli $q,\Delta,d_1$ by the Chinese remainder theorem. The common target at $q$ follows from $n-m=St$. At $\Delta$, **intersection** checks the second target $r$ from the first $l$ and compatibility $lm\equiv rn$ when $n$ is a unit.

**Shared** includes $n-m=St$, an inverse $I$ of $\Delta d_1z$ modulo $d_2 c$, and the two exterior corrections

```math
nYd_2 C_1\equiv \beta-\alpha\bmod P,\qquad
 mYP C_2\equiv \gamma-\alpha\bmod d_2.
```

**Legal** includes the four target congruences, $Ln\ne0$, coprimality of the two respective main and auxiliary moduli, $(a_2d_2c,S)=1$, an inverse $J$ of $\Delta a_1d_1 z$ modulo $a_2d_2 c$, and $h\equiv ja\bmod R,\ h=ja+D_0 k$. These are hypotheses about each row. **solve** supplies each inverse or correction given coprimality. **quotient** gives the integer $k$ from the frozen residue. The application uses the color separation, squarefreeness, compatibility, disjointness and unit tests of Moving to provide these hypotheses.

## The two cancellations

**projection** proves, for $R>0,\ (R,a)=1$,

```math
R\mid ha'-h'a\quad\Longleftrightarrow\quad
 \exists!\,0\le j<R:\ h\equiv ja,\quad h'\equiv ja'\pmod R.
```

Write $a_i=g_i e_i,\ a_i'=g_i f_i,\ G=g_1g_2,\ u=\Delta g_1 e_1 f_1,\ v=g_2 e_2 f_2$. Take positive factors from the application. **commonFactor** identifies $G=(a,a')$ when each $e_i$ is coprime to each $f_j$, using the gcds within a color and disjointness across colors. The joint inverse $Z$ is of $uz$ modulo $vc$.

Define the input phase after subtracting the small first term by

```math
\Phi=\frac{hx}{L}-\frac{h\alpha}{Ln}.
```

**oneRow** proves, modulo one,

```math
\Phi\equiv
 \frac{j C_1}{P}+\frac{j C_2}{d_2}+\frac{\alpha t j I}{d_2 c}
       +\frac{\alpha t k f_1 f_2 Z}{v c}.
```

The primed row exchanges $e_i,f_i$. The first three terms cancel exactly. **reducedPhase** then gives, with $\lambda=k f_1 f_2-k'e_1e_2$,

```math
\Phi-\Phi'\equiv\frac{\alpha t\lambda Z}{v c}\pmod1,\qquad
 ha'-h'a=D_0G\lambda,\qquad q\Delta\mid\lambda,\qquad
 G uv=\Delta aa'.
```

It retains $a,a'\mid uv$. It assumes $D_0\ne0,\ (q\Delta,G)=(u,v)=1$ and both inner unit tests. Under $(u,v)=1$, **jointUnit** proves the equivalence with $(uz,vc)=1$. **freeUnits** isolates the tests $(a_1,n)=(a_2,m)=1$ after the exterior and color conditions. Nothing requires $n$ to be a unit modulo $d_2$ or $m$ to be a unit modulo $d_1$.

## Limits and reproduction

This proves the phase identity even at zero determinant. The analytic cost of dropping the small first term, validity of the coefficient separations, treatment of zero, and the spectral estimates remain on paper. The proof makes no claim that a particular set of slots satisfies the hypotheses. The [earlier small controls](../checks/phases.py) also test wrong signs and missing factors on concrete inputs.\n\nSee the [combined Lean replay](../LEAN.md).
