# What must a conflict between several prime rows look like?

This is a necessary condition for **any** obstruction using a small number of top prime tests with full adjacent coverage. The primes may all be different at each maximum. It includes contradictions in which every two demands are compatible but three or more are not. It applies to the relaxation in [Frontier](Frontier.md), where eligibility of a span is determined by its **full** mass. Keeping the **selected** sum fixed would invalidate the elimination step.

## The common representation

For a cap $M$, let $A\ge2$ with $\sum_{A\le i\le M}1/i\ge1$. Work with one set $S\subseteq[A,M]$. Write one bit per site, a clause for every consecutive pair requiring at least one bit, and for each prime $p\le M$ its cleared congruence at $C_M=\operatorname{lcm}(2,\ldots,M)$. If $d_p$ is the largest power of $p$ through $M$, the congruence depends only on the row

```math
R_p=\{i\in[A,M]:d_p\mid i\}.
```

It says that the selected cofactors have inverse sum zero modulo $p$. This translation is exact since $C_M/d_p$ is a unit at $p$. Moreover $d_p>\sqrt M$ because $p\,d_p>M$ and $p\le d_p$. Thus rows from different primes are disjoint. Untested sites can always be set to one. This simplification ceases to be valid at fixed selected mass.

A **panel** is a set of tested primes with all the coverage clauses. Call it minimal if infeasible but feasible after deleting any one of its primes. There is a minimal panel inside any infeasible finite family. We always keep $A,M$ fixed during deletions. An equivalent general view of the defect count in [Spacing](Spacing.md) is to take all the minimal infeasible subsystems of *individual* coverage and prime clauses. The fewest violations on one selection is the fewest clauses hitting every such subsystem. Each selection's violations hit all of them. Conversely, after deleting a hitting set there can be no infeasible subsystem, so one selection satisfies all remaining clauses. Disjoint subsystems give a lower bound by counting. This elementary identity also holds if the allowed selections have further fixed conditions, assuming their domain is nonempty. The following elimination uses the freedom to change their mass.

## An essential row needs many neighbours

Suppose any at most $b$ sites in row $R_p$ can be required present in a passing mask. If a minimal panel contains $p$, more than $b/2$ **other primes** are needed. In fact more than $b$ distinct sites of $R_p$ must be next to tested sites in the other rows.

For each other prime $q$ at most two sites of $R_p$ can neighbour $R_q$. In either orientation two such sites differ by a multiple of $d_p d_q>M$, impossible. Start with a selection feasible after dropping $p$. Keep the bits in all other tested rows. Set all free sites to one and choose a passing mask for $p$ containing every site next to the other tested rows. This works if there are at most $b$ such sites. It preserves all other tests and covers every pair since two consecutive sites never both belong to $R_p$. This would contradict minimality.

[The Lean proofs](G30Panel.lean) check the two-contact bound, reassembly into a common covered selection, and the quantitative conclusion **essential** given the repair premise. The premise for large primes uses [Lift](Lift.md) on paper. This reconstruction produces a new witness with specified bits. It does not identify different witnesses.

## Consequence for the supply of positions

Write $K_p=\lfloor M/d_p\rfloor$. For all large $p$ with $K_p\ge H_p$ from [the tail result](Lift.md#a-tail-with-arbitrary-protected-decisions) at $\alpha=.37$, an infeasible minimal panel containing $p$ has size strictly greater than

```math
1+\tfrac12\left\lfloor\sqrt{K_p}/(\log K_p)^8\right\rfloor .
```

This uses the uniform estimate for **every** large prime, even though a competing proof could deliberately choose exceptional primes.

Consider an obstruction by panels of size
$o(\sqrt{\log M}/(\log\log M)^8)$
as $M$ grows, in particular any bounded number of rows. Pass to a minimal panel. Every row in it has

```math
K_p\ \ll\ \log M\log_2 M\log_3 M                 \tag{1}
```

where the subscript denotes repeated logs. Indeed the bounded primes have $K_p<p$ bounded. For the others the same upper bound holds for $H_p$, since $I_{.37}$ in Lift is bounded below by a positive constant eventually. A row with $K_p\ge H_p$ and $K_p\ge\log M$ is impossible by the size bound and eventual monotonicity of $\sqrt x/(\log x)^8$. This proves (1) uniformly.

An infeasible panel must have at least one adjacency between two of its tested rows. Otherwise take all tested rows empty and every other bit one. Thus, for a proof of the relaxed obstruction at every eligible start using such panels, take the **last** eligible start $A_*(M)=M/\exp(1)+O(1)$ by harmonic integral comparison. There must be a pair

```math
A_*(M)\le z<z+1\le M,\qquad
     z=a\,d_p,\quad z+1=b\,d_q,\qquad
     a,b\ll\log M\log_2 M\log_3 M .
```

In particular these adjacencies must keep appearing on the factor-$e$ scale. No individual forced omission is asserted at either site. This shows precisely how the location problem survives replacing a two-row argument by an arbitrary bounded family. It leaves open larger systems and contradictions using selected mass. A proof for exact sums alone need never solve this relaxed problem.

## Checks using the G27 objects

The adapter uses the existing word and projections, rows, coverage clauses and common exponent. It explicitly bypasses the endpoint requirement of Word.accepts when testing the relaxation. Its calculations are separate from the proofs above.

* Across all 78 nonsingleton spans $2\le A<M\le14$, all 32,712 assignments agreed on the cleared integer, top row tests and missing pair count. Of these, 30,296 have eligible **spans**, with just two exact selections containing their endpoints. Singleton spans cannot have the required mass.
* In [Sloan's day 29 examples](https://github.com/sloan111/open-math-agents/blob/b02d7595d7f590ced9a4f750cbacb2d162cdbc01/research/erdos287/day29/report.md) the panel $7,29,43$ on $[14,43]$ is minimal. The empty rows at 29 and 43 require 28 and 42, which row 7 can realize separately but never together. The G27 join rejects projections from the two different witnesses. On $[23,95]$ any two of $39,65,78$ can occur on row 13 but all three cannot. Yet the panel $11,13,19$ has a joint cover. Those three demands are not compulsory as a group.
* At cap 12 on $[2,12]$, the sets $\{2,3,6\}$ and $\{2,3\}$ agree on every top row, yet have respective masses one and $5/6$. They both miss adjacent pairs. Neither is an example of a feasible complete relaxed cover.
* The G29 control is replayed at power $1129^6$ with the same cofactor structure. With cofactors 7 through 18, the demands 8 and 18 are individually possible and jointly impossible. Admitting cofactor 6 gives one joint mask. This is a test of the logic at a changed boundary with no prime-neighbour assertion.

## Simultaneous restoration and comparison with Sloan

An important antecedent is [Sloan, day 29, §§11–14](https://github.com/sloan111/open-math-agents/blob/b02d7595d7f590ced9a4f750cbacb2d162cdbc01/research/erdos287/day29/report.md#L217-L287). The use of even deletions, the distinction between short rows and other rows, and the pressure on a minimal failing family are already there. In particular, for $L=\log M\ge10000$ and $d=\lceil\log L\rceil$, $K\ge7200000Ld^2$ is a sufficient uniform condition, with a smaller coefficient for large $d$ and additional finite alternatives. His simultaneous restoration protects $\lfloor84L\rfloor$ sites per qualified row. Use that effective result in its range.

Here is the consequence of using [the new lifting estimate](Lift.md) in this argument. Call a row long in **this paragraph only** when $p$ exceeds the unspecified onset for the tail theorem, and $k=\lfloor K_p/2\rfloor\ge H_p$. Make the onset large enough for all inequalities below. Every other row is short. The uniform sufficient size here is

```math
O(\log M\,\log_2 M\,\log_3 M),
```

asymptotically smaller than $L d^2$. This is an eventual bound. Close to this new threshold the guaranteed number $\lfloor\sqrt k/(\log k)^8\rfloor$ of protected decisions is **smaller** than Sloan's $84L$ at his threshold. On very long rows the new allowance can also be larger. No effective improvement near the current numerical frontier follows.

Take a feasible assignment on the short rows, keeping all sites outside them free. We may fill all those free sites. On a long row leave all odd sites selected. To make the congruence pass, delete a subset of the even sites $2d_p j$ with $.369k<j\le k$. Since $p$ is odd these sites are even ordinary integers. They lie in the span by the same harmonic estimate, since $2\cdot.369k>1+(K_p+1)/\exp(1)$ eventually. The target for the deleted inverse sum on the $j$'s is **twice** the current inverse sum on the row's cofactors. The dilation argument at the end of Lift supplies this target while avoiding any $\lfloor\sqrt k/(\log k)^8\rfloor$ specified sites. That argument works for any right limit $k<p$ at least $H_p$, since it uses just the interval $(.369k,k]$. Require avoidance of sites next to an omitted short-row neighbour. All long rows can now be repaired simultaneously if each demand count fits. Deletions on different long rows cannot be consecutive because they are even.

In a minimal failing panel containing a long row, the short rows pass by minimality. Thus for **every** such assignment at least one long row has more protected neighbours than its allowance. These involve distinct short rows. In fact for a short row $q$, (1) implies $d_q>2\sqrt M$ for large $M$. Besides the same-orientation difference test, two opposite contacts would give two positive sites of the long row whose **sum** is divisible by both powers and at most $2M<d_p d_q$, impossible. Consequently every minimal conflict either lies among short rows, with at least one adjacency between them, or requires many distinct short rows to restrict one long row. This is the same dichotomy as the cited restoration argument with changed bounds. The separate Lean elimination lemma checks the single-row logic. This simultaneous, even-site argument and the numerical asymptotic thresholds are written deductions.

## Finite controls on the two transfers

Across **900** prime subfamilies on the eligible spans through cap 14, enumeration of all covered subsets agreed with assembling disjoint row masks and filling every free site. There were 85 inclusion-minimal failures. All 170 essential-row checks passed. These small failures have just two rows. The 14–43 example above supplies a separate genuinely three-row test.

For the numerator lift, take outer prime 151, auxiliary primes 19, 23 and 29, and cofactors through five. The inverse sums on the three rows reach only **16 of 19**, **21 of 23**, and **24 of 29** residues. Of the 76,039 possible integer numerators in the closed real mass band $[.35,.45]$ on denominator $60\cdot19\cdot23\cdot29$, 27,654 failed an auxiliary condition. Every other numerator lifted to an exact rational sum in the band, with a final correction from divisors of 60. Together they covered all **151** outer residues. The code reconstructed and checked the denominators and final sum. This is a finite check of the information transfer. It does not test a numerical onset for the asymptotic sieve.
