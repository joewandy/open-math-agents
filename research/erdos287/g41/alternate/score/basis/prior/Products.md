# Product sizes on the original sample

This scale calculation is retained from the earlier score experiment. The [reserved version](../../../reserve/Removal.md) uses the same upper bounds, with the modified wheel described there.

## 1. Scale and notation

In G41 use reservation 1, $k=11\cdot2^{4079}$ and any $M\ge\mathrm{Receipt.cut}$. Put $X=SM/D$, $V=\log X$, $N_0=.002X/W$, $Q=X^{1-1/k}$. The nodes are $n=r+Wt$ with $2.997X<n\le2.999X$. Write $\mathcal I$ for the resulting half-open interval for $t$ of length $N_0$. The wheel has density $\rho=\varphi(W)/W$ and contains all primes through $Z=\lfloor 2^{k^{3/2}}\rfloor$. Let $E$ denote a complete cycle of independent uniform residues of $t$ at all primes appearing outside the wheel. The distinct roots for different labels at each such prime are crucial.

The input inequalities are in g41/formal/rows/G41Cutoff and G41Roots, wheel/G41Progression, moment/G41Scale and G41Rate. In particular $\log V>5000\cdot4083 k^2$, $V\ge10^{60} k^{10}$, $p>Z\ge k^{902k}$ outside the wheel and $\rho\ge k^{-2}$. We have $I\ge1$ and $J\le 1+V$. Thus
$$
 N_0\ge X^{1-1/(10k)},\qquad
 100 k^6(1+V)^{18k^2+2k}\le X^{1/(10k)}.
$$
For the first bound, $\log(500W)\le \log500 + Z\log Z\le\sqrt V$. For the second, use $\log(1+V)\le2\sqrt V$ and the lower bound on $V$. Any power $(64k)^{\omega(q)}$ on these squarefree products is at most $q^{1/(10k)}$, since $p^{1/(10k)}\ge k^{90.2}$. The same holds for $[4k(1+k)^2]^{\omega(q)}$.
