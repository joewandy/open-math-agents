# The phase after enlarging the sum

An actual summand has two short integers, targets, auxiliary corrections and a long-variable residue. The proof of [(10)](../assign/Moving.md#the-two-choices-in-the-remaining-square) enlarges a **nonnegative** sum over the free variables before opening the square. New points in that rectangle need not have any of the original exterior data. Applying the original [two-row identity](../projection/README.md) unchanged to every such point would assume too much.

[G41Bridge](G41Bridge.lean) separates what is needed before and after that enlargement. It imports the three finite proofs at their recorded hashes. The letter $p$ in the code is a record of parameters.

## The two domains

1. **removeExterior** applies to an original row. Take the one-row identity with both complementary factors equal to one. Apart from the small first fraction, the phase is the sum of one exterior term, constant over the inner sum, and

```math
\frac{\alpha t k I}{a_2c},\qquad
    \Delta a_1 z I\equiv1\bmod a_2c,\qquad h=ja+D_0 k.
```

   This is the phase retained inside the absolute square. The size of the small fraction, the independence of the other coefficients and the inequality enlarging the square are paper steps.
2. **units**, **restricted** and **enlarged** take $c,z$ as independent integers. Neither **Shared** nor **Legal** is a hypothesis of these statements. Only the factors, their disjointness across colors, the two modular inverses and a nonzero denominator are needed for the phase comparison. For $a_i=g_i e_i,\ a_i'=g_i f_i,\ u=\Delta g_1e_1 f_1,\ v=g_2e_2 f_2$, a common inverse $Z$ of $uz$ modulo $vc$ restricts to $f_1Z$ modulo $a_2c$ and $e_1Z$ modulo $a_2'c$. The two individual inverses can use any representatives. Subtraction gives

```math
\frac{\alpha t(k f_1f_2-k'e_1e_2) Z}{vc}\pmod1.
```

   No short pair or compatible long-variable residue at the enlarged point is needed. The common index $j$ is still summed exactly once per compatible frequency pair by **projection**.

## What is transferred

**retain** obtains the signed quotient $k$ from the frozen residue. **quotientAfter** only uses these two conditions per row, the factors, $D_0\ne0$ and $(q\Delta,G)=1$. Write $G=g_1g_2,\ \lambda=k f_1f_2-k'e_1e_2$. Then $ha'-h'a=D_0G\lambda$ and $q\Delta\mid\lambda$. With $G=(a,a')>0$, positive integer products, nonzero determinant and $\alpha t\ne0$, **toSpacing** proves the equation and nonzero and divisor conditions of the [spacing estimate](../spacing/README.md). In particular, $a,a'$ divide $uv$, and $|t|$ divides the nonzero $|\alpha t\lambda|$. The window bounds, weights, assignment of labels and application to the entire array remain separate.

For the next trace, **actualModulus** gives, for $b=\Delta b_0$,

```math
uv b_0=\operatorname{lcm}(ab,a'b).
```

For $q_*=\Delta q$, write $w$ for the unit representative on that trace and $i$ for a rotation. **residuePair** identifies each pair of signed frequencies of [Reduced](../assign/Reduced.md#column-at-the-second-cusp) modulo one with exactly **Side** in the [modular count](../trace/README.md). The underlying phase is

```math
\frac{\alpha t w}{aa'bD_0}+\frac{i}{q_*D_0}.
```

Multiply by $a'$ or $a$ respectively, taking the second sign outside. For both representatives the rotation term in the numerator is $i aa'b$, including when $G>1$. The result is an equivalence of congruences. It does not prove Poisson summation or give the bounds for the frequency windows.\n\nSee the [combined Lean replay](../LEAN.md).
