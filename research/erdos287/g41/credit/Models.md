# What the divisor tests can detect in finite models

These are comparison distributions. They do not use actual integer factorizations, the G41 shift equation or its squared weight. They test proposals that rely on a limited collection of observations. An obstruction here does not rule out 0.086 for the integers.

## Geometry and the observation rule

A hit in any of 11 groups makes that group occupied. Avoiding separations of 3 through 8 forbids 33 pairs of groups. Research Workspace [verified the cap of three](rw/mask.rw), [rejected a cap of two](rw/two.rw) using groups 8, 9, 10 and [excluded a proposed configuration](rw/refine.rw) on a single refinement step. [Independent enumeration](checks/marks.txt) finds 45 of 2,048 masks allowed, including exactly 11 triples. Every cyclic triple is allowed, hence these are all the triples. Equal sharing among actual hits pays one per occupied group. No payment satisfying the budget can do better.

Set $k=11\cdot 2^{4079}$ and $d=T/k$ with $35\le T\le36$. Use a mesh of $n$ slots with $nd\le1$. Each label independently becomes active with probability $nd$. An inactive label has no hit and no marks. An active label carries a partition of $n$. The single part $(n)$ denotes a hit. In the reference law the parts are the cycle lengths of a uniform permutation. A mark $q$ selects $b_j$ parts of size $j$ from $a_j$ available ones, so its multiplicity is $M_q=\prod_j\binom{a_j}{b_j}$. The empty mark on an active label is 1. For $|q|=\sum_j j b_j\le n$, conditional on activity the expected multiplicity is
\[
 \frac1{z_q}, \qquad z_q=\prod_j j^{b_j}b_j!.
\]
Indeed one chooses disjoint cycles and freely permutes the unused points. For $|q|=n$ this gives the probability of the whole partition. The expected number of hits over all labels is $T$. A short mark has $|q|\le\lfloor .474n\rfloor$.

## First example with all short marks

Take even $n\ge40$, $m=n/2$. Choose each cyclic triple with probability $1/12$, or the empty set with the remaining $1/12$. This enables each group with probability $1/4$. Conditional on that choice, use independent active profiles as follows.

* Outside the chosen triple, take an ordinary permutation of $m$ and append a part $m$. There are no hits.
* Inside, condition the permutation of $m$ on an odd number of cycles. Append $m$ unless there was just one cycle. Replace that case by the single part $(n)$.

Every short mark leaves at least two unused points in the permutation of $m$. After selecting its cycles, composition by a transposition of two unused points switches the parity of the remaining permutation. Thus conditioning on parity preserves every short expected multiplicity. The added and merged parts are invisible to those marks. Given activity and enablement the hit probability is $2/m=4/n$. Averaging restores the original probability $d$ per label.

Products of short marks on distinct labels, even with one extra label required to hit, have the same expectations as in the independent reference law. This also covers a mark on that hit label since its profile is known. An adaptive calculation expanding into a linear combination of these tests and using a capacity inequality valid on all these profiles cannot establish 0.086. Indeed all hits are confined to the enabled groups. The expected total payment is at most $11/4$, giving at most $11/140$ per hit at rate 35. [marks.py](checks/marks.py) checks 16,157 short moments per alternative law across four mesh sizes using integers. A longer test distinguishes this construction. The expected number of half-size parts conditional on activity is $1+1/(2n)$ instead of $1/m$.

## Stronger example with more observations

For $n=21$ choose a cyclic triple uniformly, so each group is enabled with probability $p=3/11$. Write $x_s,z_s$ for the enabled and disabled masses of profile $s$, including the state probability and scaled by 21. To sample a profile conditional on the state and activity use $x_s/(21p)$ or $z_s/(21(1-p))$. The [430 rational entries](checks/weights.txt) use zero-based lexicographic partition indices, adding 792 to the disabled ones. All omitted entries are zero. The exact [verifier](checks/calibrate.py) checks the following properties.

* The only hit masses are $x_{(21)}=1$ and $z_{(21)}=0$. Both states have the right short moments for all 97 marks through size 9.
* The mixture matches every one-part and two-part mark of total size 10 through 20, 91 additional tests. It matches the full masses of 176 of the 792 profiles, including all with at most three parts and all with minimum part at least two.
* All hits still lie in one triple, so the share is at most $3/35<.086$. A marked hit has no other hit in its group with probability $(1-d/p)^{k/11-1}<e^{-11}<1/20000$. Thus the singleton test of [Square](Square.md) needs information beyond these observations.

The witness came from fixing $p=3/11$ in the first linear program of [refine.py](checks/refine.py), finding a support with a floating solver, and solving for the 430 masses by rational elimination. Verification uses no optimizer. In the saved example the conditional mean of the mark $(10)$ differs between states. On two distinct labels in the same group the excess over the product of marginal means, in squared prime units, is $p(1-p)(a-b)^2>0$ for the two conditional means $a,b$ in prime units. [The certificate](checks/calibrate.txt) gives the exact value. This suggests testing products of longer marks on two labels. Their total mesh cost is $20/21$, and $20/21+.025<1$. A test requiring a prime and a mark of size $10/21$ would exceed the available one-prime allowance.

## What the refinement proves

Consider only two-state models with a common conditional profile law on all labels in a state, independent draws across labels given the group states, and uniform activation independent of the states. Here $p$ is variable. For each new mark require its correct marginal and the matching product moment on two different labels in the same group. Then $p(1-p)(a-b)^2=0$ forces agreement of the two conditional mark means whenever both states have positive mass. This implication is special to the model. Two actual shifted integers need not be independent given a group state.

In scaled units let $w_q=21/z_q$. The linear program has nonnegative masses $x,z$, prime entries 1 and 0 respectively, and minimizes $p$ subject to
\[
  A x=p w,\quad A z=(1-p)w,\qquad B(x+z)=w'.
\]
Rows of $A$ count short marks and the new conditionally matched marks. Rows of $B$ count the remaining unconditional marks and complete profiles specified above. [The search](checks/refine.txt) tried 0, 1, 6 and 42 extra marks of size 10. Six is every one-part and two-part mark of size 10. Forty-two is every partition of size 10.

[dual.py](checks/dual.py) independently checks [integer multipliers](checks/dual.txt) for the last two cases. Call the three blocks $u,v,h$. Let $L=(v-u)w>0$ and $B_0=vw+hw'$. In every nonprime column of $uA+hB$ and $vA+hB$ the coefficient is at most $\epsilon$, the larger of zero and the largest coefficient. Their total nonprime mass is 20. The enabled prime column has coefficient $u_\varnothing$. Multiplying out the equations gives
\[
     B_0-pL\le u_\varnothing+20\epsilon .
\]
The resulting [exact lower bounds](checks/certified.txt) exceed 0.2742191 and 0.3007471, respectively. The first rules out all hits being confined to an enabled triple under the model assumptions. For the second, the expected occupied count is
\[
 11p(1-(1-d/p)^{k/11})\ \ge\ 11p(1-\exp(-T/(11p))).
\]
The right side increases with $p$ by $e^x\ge1+x$. At $p=.3$ and $T\ge35$ it exceeds $11(.3)(199/200)>.086(35.122)$. Thus this stronger model does clear 0.086 at the G41 rate. The conditional independence used in the calculation has no proof for the original problem.

The linear combination $f=(v-u)A/L$ has mean one in prime units under the reference law. On full reference profiles its prime score minus its total negative cost exceeds .3007471 in the last case. [The arithmetic test](rw/bias.rw) checks that this net value with an additional excess at most .026 would suffice at the real rate. The full reference distribution need not hold for a feasible mixture in the program. [The arithmetic score](Score.md) instead uses a different scaling, rounded prime sizes and its own negative-cost bound on the progression.

## Other searches

The [staged search](checks/stages.py) tested costs before selecting the 21-slot certificate. It used total size through $.474n$ conditionally, then added unconditional single and double marks, two- and three-part profiles and profiles of at least four parts with least size at least $.055n$. The [log](checks/stages.txt) covers 17, 21, 25 and 27. The slower run was stopped after 27, so there is no result at 29. A separate [sensitivity run](checks/sensitivity.txt) used conditional marks through $.4875n$ and the indicated stages only. The same driver with the `--wide` option includes a time limit on the numerical solver. All its listed solves returned. These are exploratory floating point calculations, with mesh and solver sensitivity, including slightly nonmonotone values in the 21-slot search. Only the rational witnesses and certificates above are used for conclusions.
