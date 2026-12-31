# G9 · Keeping the short prime rows while correcting the mass

This is a **paper proof for review**. It addresses both ends of
the span. The new conclusion has an explicit error in **mass**.
It does not give an unconditional test based just on the two endpoints.
The inputs are the [explicit repair construction](effective.md), its
uniform extension, the disjoint-row proof
and a counting argument from the adaptive test.

## Result

Let $N,m,b$ be integers with

```math
\begin{gathered}
 L=\log N\ge4800,\quad \ell=\log L,\quad
 .99N\le b\le N,\qquad .99\le h=\log(b/m)\le2.01,\qquad I=[m,b]\cap\mathbb Z,\\
 S=\sqrt N,\quad t=\lfloor\log_2N\rfloor,\quad A=t^{19},\quad
 Q_{\rm in}=\operatorname{lcm}(1,\ldots,\lfloor N^{.501}\rfloor).
 \end{gathered}
```

Thus $.13N<m<.372N$, and every interior construction below lies
in $I$. Call a prime $P\le N$ **short** if $K_P=N/P<A$.
A pattern specifies a selection or omission on all the multiples
in $I$ of all short primes. A word selects both endpoints and
at least one endpoint of every adjacent pair. It is on the input
grid if its mass $R(U)=\sum_{n\in U}1/n$ satisfies
$Q_{\rm in}R(U)\in\mathbb Z$.

For a pattern admitting a word let $r_-,r_+$ be the minimum
and maximum mass of any word with the pattern, **ignoring all
other arithmetic**. These are path calculations. The maximum
takes every unspecified site and the minimum is computed by keeping
the least cost for each last bit, disallowing two consecutive zeros.

**Necessary.** An exact word of mass one with the pattern gives an
input grid word with the pattern, and $r_-\le1\le r_+$.

**Sufficient.** Suppose there is an input grid word with the
pattern. Then there is an exact word retaining that pattern if

```math
r_-\le1-5000/L^{11},\qquad
                      r_+\ge1+5000/L^{11}.                         \tag{1}
```

Only the short prime choices have to be reused. The error is below
$1.7\cdot10^{-37}$ at $L=4800$. This error is much larger
than $1/N$. Successively peeling one ordinary site cannot use
it as a substitute for checking the two margins.

## Starting choices

Take any input grid word $U$. Keep the short pattern. For each
prime $P>S$ with $K_P\ge A$, enlarge the selection on its row
to an inclusion-maximal legal one. When $P\le N^{.501}$ take
every site on that row, since they are all ordinary on the input
grid. Otherwise the test on the row is just the inverse sum modulo
$P$, by coprime residuals. No contact or endpoint is lost.
Continue to call the result $U$.

Use $R_0=L^6,\ \eta=L^{-5},\ H=64L,\ B=L^{19}$.
On a long row $P>S,\ K_P\ge A$, fewer than $2\eta K_P$ of
the omitted sites $Pj$ have a cofactor with **any** prime factor
above $R_0$. Otherwise reserve one of those holes, realize the
negative of its inverse with the others by
[(7) in the explicit proof](effective.md#an-adjustable-set-on-a-large-prime-row),
and fill this nonempty collection of holes. That proof requires
$K_P\ge B$, with the factor test on each used cofactor. Its
count does not require $j>B$.

## An ample supply of centers

The next estimate initially ignores every occupancy. For every
long prime $P>S$, except rows of total weight
$\sum K_P<N/L^{15}$, there are at least $300 K_P/L^2$ even
sites $n=Pj\in(.40N,.95N]$ where $j$ has a prime factor
greater than $R_0$, and each neighbor has a prime factor in
$(A,A^2]$. A neighbor cannot be in a short row. If any prime
above $S$ divides it, its cofactor has a prime factor above $R_0$.

Use the second moment from the adaptive test
with $Z=A^2$ and the upper block range extended to $S$.
The same cofactor restriction on the even indices in the common
interval gives at least $.08K$ eligible indices per block
$K\le K_P<1.1K$. Our marker reciprocal sum $\lambda$ now
lies in $(.69,.70)$. The same count of ordered markings $X$
has

```math
\mathbb E X>.037K,\qquad
            \operatorname{Var}X\le5 K^2/A.
```

Indeed the bound for the pair terms is
$2\lambda^2(K+K^2/A^2)$, and that for the single terms is
$4\lambda^3(K+K^2/A)$. We have
$Z^4=A^8< S\le N/K$ since $\log A\le20\ell$.
Thus $X(P)<.020K$ costs at most
$1.1\cdot14\cdot5N/(.017^2 A)$ in weight per block.
There are at most $6L$ blocks. Dividing $.020K$ by
$(L/\log A)^2$ gives the claimed count since
$.020(19\ell)^2/1.1>300$. Fix these candidate sets.

## Pruning two kinds of rows together

Start with $Q=\operatorname{lcm}(1,\ldots,\lfloor S\rfloor)$.
As before $\mathcal B$ consists of the first missing powers at
most $S$, one per affected prime. Put $\sigma=\sum_{v\in\mathcal B}1/v$.
Start with no frozen long prime rows and denote their total weight
by $W$. For the current choices let $F$ consist of all
**original holes** of $U$ in any of the following classes.

* Multiples of $\mathcal B$ and sites with a proper prime power
  above $S$.
* Sites on short prime rows or on frozen long prime rows.

Take the blocks of even $d$ and primes $H<r\le1.5H$
from [explicit repair](effective.md#choosing-the-small-powers-and-protecting-the-holes).
As there, $dr$ is usable if $dr\mid Q$ and neither neighbor
is in $F$. A block is kept when at least $.55$ of the primes
are usable. Use these two removal rules until neither applies.

1. If some power $q\mid Q$ divides fewer than $N^{1/4}$
   kept block indices, drop it and all higher powers of its base
   from $Q$.
2. Freeze a long prime row $P>S$ if fewer than $100K_P/L^2$
   candidates from the preceding section have $j\mid Q$ and
   both neighbors outside $F$. Only previously unfrozen rows
   are tested for this step.

The process is finite and $F$ can only increase. We claim

```math
W/N< 200/L^{14},\qquad \sigma<10^4/L^{16}.              \tag{2}
```

The point of filling each long prime row maximally was to limit
the added holes in a freeze. Freezing a row can cost many sites,
but only a small fraction of them interfere with the small-power
count after the smooth cofactors have been accounted for.

### The small-power calculation

For application of the pruning argument from explicit repair, use as
the thin class $j\le A$ or all prime factors of $j$ at most
$R_0$, instead of $j\le B$ or smooth. Separate thin neighbors
at $j=N^{.44}$. The following are the changes to the estimate
(6) of that proof.

* For the normalized sum through $L^{24}$ replace $20.1\ell+5$
  by $20.1\ell+13$, since $19\log(t/L)<8$. The bound beyond
  $L^{24}$ stays at $.21\ell$.
* The range from $N^{.30}$ to $N^{.44}$ has normalized weight
  at most $.05\eta$ by (3) there and $k/\varphi(k)<5$.
  The progression logarithm in that range is at least $.05L$.
  Consequently the one-neighbor bound is still

```math
2(20.1\ell+13)/(.45L)+2\cdot.21\ell/(.19L)
                        +2\cdot.05\eta/(.05L)<.18 .
```

* Above $N^{.44}$ the smooth reciprocal tail is at most
  $L^{-18}$. In the product proof (4) there use
  $5/\log R_0<.10$ and the geometric remainder bound 5
  from the disjoint-row proof.
  The series $\sum_{i\ge1}5^i/(i\,i!)<39$, by summing through
  20 and bounding the tail geometrically. Thus the log of the tail
  bound is at most

```math
\log(1.8\cdot6\ell)+1.017(39+.10)+.5
                            -(.44\cdot5/6)L/\ell<-18\ell .
```

  The margin increases with $L$. Proper powers above $S$
  cost at most $N/L^{18}$ sites by the same integral comparison
  as in (1) of the branch argument,
  with exponent .5.

In particular all holes in $F$ outside the multiples of
$\mathcal B$ and the thin neighboring class up to $N^{.44}$
fit in an error set $E$ of size at most

```math
|E|\le 2N/L^{18}+2\eta W<2\eta N ,
```

using $W\le.7N$ by the prime reciprocal estimate and the original
maximality. For example we can take all sites counted in the last
bullet and all original holes on frozen long prime rows with a
cofactor prime above $R_0$.

Now the [no-cascade proof](effective.md#the-losses-cannot-cascade)
through (12) there applies unchanged. For clarity, its hypotheses
are the same block count and power removal rule, the $.18$
progression bound, monotonicity of $F$, and the uniform upper
bound $3\eta N$ on $|E|$. A freeze without a small-power
removal cannot violate any cap on missing powers. At the final
stage, (12) charges at least $.00055N/(qL^2)$ distinct centers
for each first missing power $q$. These sets are disjoint, and
each member of the final $E$ can block at most two. Thus

```math
\sigma\le (2/.00055)L^2 |E|/N
                 \le7300(L^{-16}+L^{-3}W/N).                     \tag{3}
```

The conclusion (13) there on the size of the union of kept blocks
also holds, using the bound on $E$ just proved.

### The long-prime calculation

At the final state every frozen row still fails its test. At an
initial candidate, $j\le S$. To lose $j\mid Q$ the site must
be a multiple of $\mathcal B$. A neighboring hole in $F$ must
be due to a multiple of $\mathcal B$, a proper power above $S$
or a frozen prime with a cofactor prime above $R_0$, by the
marker property. These are the only losses. A center has a unique
prime factor above $S$, so across all rows any position can be
charged at most three times, counting itself and two neighbors.
Writing $w_0=W/N$ gives

```math
(200/L^2)(w_0-L^{-15})\le3(\sigma+L^{-18}+2\eta w_0).
```

Combining with (3) proves (2). For example the coefficient of
$w_0$ on the right after normalization is at most
$109.5/L+.03/L^3<.023$. Then (3) yields the asserted bound
on $\sigma$. The frozen list and $Q$ are now fixed.

## Preparing the input on the smaller grid

Put

```math
D=Q\prod_{\substack{P>S,\ K_P\ge A\\P\ {\rm unfrozen}}}P,
            \qquad D_*=\operatorname{lcm}(D,P_{.32}).
```

Among the sites in $I$, all short prime rows are nondivisors of
$D$, and there are at most

```math
(\sigma+L^{-18}+W/N)N<201 N/L^{14}              \tag{4}
```

other nondivisors. For the latter bound split off any multiple of
$\mathcal B$, proper power above $S$ or frozen prime.
The arithmetic of the few nondivisors cannot simply be dropped.
We first produce a word $U_1$ on the $D$ grid such that

1. the short choices are exactly the specified pattern,
2. every odd nondivisor of $D$ omitted in $U_1$ was a hole in $F$.

Here we detail why the previous proofs can be applied to this
different multiplier and the larger span.

**Powers through $N^{.32}$.** In
the small-power supply
take as $\mathcal G$ all unfrozen primes with $K_P\ge N^{.18}$.
They are included in $D$ and the sum of the other long reciprocal
primes there is at most $W/N<10^{-5}$ by (2). This is the only
use of the estimate (2) from that note in its marker count.
The proof thus supplies $p-1$ even centers for each
$q=p^\alpha\le N^{.32}$ missing from $Q$, with $p\nmid j$,
$n=qj$ and $j,n-1,n+1\mid D$. They are distinct divisors of
$D_*$, and not divisors of $D$. All are interior here.

**From the input grid down to $D_*$.** Use the directed steps of
the disjoint-row proof
from $D_*$, with input word $U$. We need no initial addition
reserves. In the marking use just items 2 and 3. Its estimate (7)
holds since the sum in question divided by $N$ is at most
$2\sigma+L^{-18}+W/N$. Indeed $K_q\ge N^{.32}$ excludes the
short prime rows. All other counting hypotheses are unchanged.
The proof uses the exact centers in $(.40N,.95N]$, strictly
interior here, and (3) there only for their own indices. It does
not need any bound on the mass until the final coarse adjustment,
which we replace below. Thus the same proof yields $P_{.501}\mid D_f$.
Its reverse steps starting with $U$ give a word on the $D_*$
grid. No short prime is ever resolved, since these steps require
$K_q\ge N^{.0755}> A$. Nor can a required auxiliary fill occur
on a short row, since it has to divide the multiplier at that step.
There are no new odd holes.

**From $D_*$ down to $D$.** Fill the $p-1$ centers and their
neighbors just described, then use the descending exponent rule
to reach the $D$ grid. Every added site divides $D_*$.
The short rows are unchanged. Again every new omission is even.
Every odd nondivisor hole left over from $U$ belongs to $F$
by definition of $D$. This proves both requirements on $U_1$.

## Making the final correction inexpensive

We use only **even** deletion sites and prepare all their neighbors
as occupied. All these deletions divide $D$. Their odd neighbors
are outside $F$, so an odd nondivisor neighbor already belongs
to $U_1$. There are two kinds of reserve.

**The small grid.** Use the kept blocks of the final $Q$. For
each prime base take $N^{1/4}$ kept blocks rounded up whose
indices are divisible by its highest power in $Q$. Together
these use at most $2N^{3/4}\cdot1.5H$ sites. Add more whole
kept blocks until the union $C$ of their usable centers, counted
without repetition, satisfies

```math
100 N/L^{11}\le |C|\le101 N/L^{11},\qquad
           100/L^{11}\le w=R(C)\le 303/L^{11}.                   \tag{5}
```

This is possible by the size bound (13) in explicit repair and
the maximum size of one block. All sites exceed $.38N$.
The [small grid proof](effective.md#the-reserve-of-even-centers-gives-an-entire-grid)
shows every point of $Q^{-1}\mathbb Z$ in $[w/3,2w/3]$
is attainable by a subset of $C$. It uses the lower count of
kept blocks per highest power, which was preserved. The only
change in the damping argument is to use (5) in the intermediate
range, giving $N\exp(-100N^{.2}/L^{11})<.01$.
All phases use the same $.38N$ lower bound for these sites.

**The unfrozen primes.** On each unfrozen long prime row let
$V$ be the surviving even centers with $j\mid Q$ and both
neighbors outside $F$. Thus $|V|\ge \rho K_P$ with
$\rho=100/L^2$ and all indices have a prime factor above $R_0$.
A subset of at most $L^9$ centers suffices for all residue
corrections on that row.

To verify this, the proof of (7) in explicit repair with fraction
$\rho$ gives, for every $0<h'<P$, more than half the indices
in $V$ with

```math
\|h' j^{-1}/P\|>\delta
        =\rho\log R_0/(8L\log K_P)\ge150\ell/L^4 .
```

Choose each independently with probability $L^9/(2|V|)$.
With positive probability at most $L^9$ sites are chosen and for
each $h'$ more than $L^9/8$ of those good for that frequency
are chosen. For the upper tail use the exponential moment with
base 2, giving $\exp((1/2-\log2)L^9)$. For the lower tails use
base $1/2$, giving at most
$\exp((\log2-1)L^9/8)$ per frequency. The sum of these bounds
over all tests is less than one. Fair independent subset choices
on this small pool now give Fourier magnitudes at most
$\exp(-L^9\delta^2/4)<1/P$ away from zero, proving the assertion.
The union $V_*$ of one such pool per prime has size at most

```math
L^9\pi(N/A)\le 1.256 L^9 N/(A\log(N/A)) < N/L^{11}            \tag{6}
```

since $t>1.4L$. Its sites are disjoint from $C$, whose
members divide $Q$.

## Completing the word

Prescribe all nondivisors of $D$ according to $U_1$. From a
word of mass $r_-$ with just the short pattern, impose these
additional prescriptions, filling both neighbors within $I$ of
every new omission. Any prescribed neighbor so filled already had
to be selected in $U_1$. Also fill $C,V_*$ and both of their
neighbors. The even centers divide $D$, and the preceding
observations on the odd neighbors show that these fills too
respect all prescriptions. Endpoints stay selected. The resulting
word lies on the $D$ grid since it differs from $U_1$ only at
divisors of $D$. It has mass at most

```math
r_-+24(201/L^{14}+102/L^{11})<1-2000/L^{11}
```

by (4)–(6), using at most three changes per site and $1/m<8/N$.
At the other extreme, filling every divisor of $D$ gives mass
at least $r_+-8\cdot201/L^{14}$.

Fill the remaining holes one at a time until first reaching
$1+w/2$, with overshoot at most $8/N$. This is possible by
(1) and (5). For each unfrozen prime $P$, use its reserve to
delete the required residue of the sum multiplied by $D$
modulo $P$. The available residues are the inverse sums times
the unit $D/P$. Deletions on other rows contribute zero modulo
$P$. The remaining sum is now on the $Q$ grid, with excess
$x$ above one satisfying

```math
|x-w/2|\le 8/N+8/L^{11}<w/6 .
```

Delete a subset of $C$ of mass $x$. All deletions were at
interior even sites with their neighbors present. This proves
sufficiency including preservation of the entire short pattern.

## Consequences for the span

Write $T$ for the set of sites on short rows, and $z=R(T)$.
For each possible cofactor $j\le A$ the prime reciprocal sum
on $[m/j,b/j]$ is at most $1.05h/L$. Indeed $u=\log(m/j) \ge L-2.1-20\ell>.96L$, so the [prime reciprocal estimate](effective.md#estimates-used-throughout)
bounds this by $h/u+1/u^2+\exp(-u)$, including the lower
endpoint. Hence

```math
z\le1.05h(1+\log A)/L\le .038h.
```

The maximum fills every unspecified position, giving
$r_+\ge h-z$. For the minimum first select one parity uniformly
at random, and also both endpoints. Charge changes against this initial word.
An additional selection costs at most $1/n$ with probability
at most $1/2$. Each prescribed omission can require deleting
an occupied site and filling both its neighbors. This happens
only for one initial parity and costs at most
$1/(n-1)+1/(n+1)-1/n\le1.001/n$. There is no pair of prescribed
adjacent omissions. Overlaps in the fills only decrease the cost.
Consequently

```math
r_-\le h/2+.501z+3/m\le .51904h+3/m,\qquad r_+\ge .962h.
```

For **$1.04\le h\le1.92$** every input grid word therefore
lifts to the existence of an exact word, preserving its short
pattern. In particular in this span existence on the input grid
and existence at mass one are equivalent.

For $h\le1.5$ only the upper margin can matter, and for $h>1.5$
only the lower one. If the grid problem is feasible, take the
largest $r_+$ over patterns realized on the input grid in the
first case, or the smallest $r_-$ in the second case. This single
number decides existence except for a strip of width $5000/L^{11}$
at one. In particular, if the best upper value lies below one,
or the best lower value above one, exactness is impossible. At the
opposite edge of the strip (1) suffices. The strip still contains
many possible rational values.

The branching test can retain the whole pattern
as specified data rather than merely covering its contacts.
Check the legality of each short row, the required endpoints
and the internal contacts, then make the omitted short sites demand
their external neighbors. The extension from $m\le .37N$ there
to $m<.372N$ uses the same interior centers in $(.40N,.95N]$.
Never enlarge its rows. The proof only maximizes nonspecial long
rows and uses marks that avoid all short rows. This also gives
a finite procedure by enumerating patterns for the extrema.
Its cost can greatly exceed deciding the unweighted grid problem.
