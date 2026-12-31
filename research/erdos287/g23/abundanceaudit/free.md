# A linear number of bits can be prescribed independently

Under the central span $L=\log N\ge4800$, $.99N\le b\le N$, $1.04\le h=\log(b/m)\le1.92$, start with **any** subset of $I=[m,b]\cap\mathbb Z$ whose reciprocal sum lies on the grid of the least common multiple through $N^{.501}$. Both endpoints can be required selected or left free, and the input may miss arbitrary pairs. Fix its pattern on $T$, the short rows of [the recovery proof](../abundance/recovery.md).

There exists a set of $\lfloor N/1000\rfloor$ even interior positions outside $T$ such that **every assignment** there is realized by an exact sum retaining the short pattern and every initially selected endpoint. All these exact sums have the same missed pairs, a subset of the original missed pairs. In particular any minimizing pattern of missed pairs that occurs at exact mass one admits at least $2^{\lfloor N/1000\rfloor}$ realizations with the same short bits. This is a statement about projection onto a common set of coordinates. Bits elsewhere can change as the assignment changes.

## Proof

Take the [G9 preparation](../abundance/recovery.md#the-preparation-from-g9), obtaining $Q,D,U,C,V,w$. Let $H$ denote all nondivisors of $D$ in $I$. The [short mass bound](../../notes/edge-mass.md#consequences-for-the-span) gives

```math
z=R(T)\le1.05h(1+\log A)/L <.0371h,\qquad
  |T|/N\le\log A/(L-\log A)+1/(L-\log A)^2<.0371
```

by the prime reciprocal estimate. For both use $\log A\le19(\log L+.372)$. The ratios decrease from 4800.

Take even positions in $(.80N,.98N]$, discarding those in $C\cup V$ and those in, or adjacent to, $H$. Each member of $H$ excludes at most two even positions. Thus there remain at least

```math
.09N-1-2(.0371+201/L^{14})N-102N/L^{11}>N/1000.
```

Choose any $\lfloor N/1000\rfloor$ of them, denoted by $Z$. This set can depend on the preparation. Prescribe its bits and put ones on both neighbours of every member.

Make a light choice starting from one random parity, imposing the short pattern, and selecting any previously required endpoints. At a changed short bit that becomes zero, fill both neighbours **outside** $T$ within the interval. A missed pair now has both ends omitted in $T$. The expectation of the mass is at most $h/2+.501z+3/m$, by the usual parity estimate. Each short bit changes with probability one half before imposing endpoints. A change from one to zero costs at most $1.001/n$ counting both possible fills. Without both neighbours the cost can only decrease. Fix a parity with this upper bound.

Next impose every bit of $U$ on $H\setminus T$, filling neighbouring divisors of $D$ at each such omission. Select all of $C\cup V$ and their neighbours. This respects the nondivisor bits by the preparation. Impose $Z$ as above. Every missed pair now has both ends in $H$, and consists of two omissions of $U$. The low mass is at most

```math
h/2+.501z+3/m+24(201/L^{14}+102/L^{11})+.003/.79 < .9996.
```

The last cost allows three changes per prescribed site in the upper part of the interval. At the other extreme, selecting all free divisors of $D$ gives mass at least

```math
h-z-8\cdot201/L^{14}-.001/.80 >1.0001.
```

These choices agree with $U$ at every nondivisor of $D$. Between the two, fill sites one by one up to the first crossing of $1+w/2$. Use the [original final corrections](../../notes/edge-mass.md#completing-the-word) on $V$ then $C$. The overshoot plus total cost on $V$ is at most $8/N+8/L^{11}<w/6$, so the remaining excess is in the available middle third on the $Q$ grid. All deleted sites are interior even sites outside $Z$ with both neighbours selected. Thus the missed pairs are exactly the adjacent pairs of fixed omissions in $H$, independently of the assignment. By construction the preparation lost none of the original coverage. If an input was already minimizing, strict inclusion of this missed-pair set in its original one is impossible.

This proof is conditional only on the cited paper inputs. It does not settle which minimizing patterns exist or prove that the minimum is positive.
