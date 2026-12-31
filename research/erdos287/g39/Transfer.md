# What changed in two investigations

The [model](estimate/model.py) and its rational [solver](estimate/affine.py) check the algebra **conditional on the entered hypotheses**. The use of each estimate requires its own mathematical justification.

## Raw lengths and the chosen inequality

For G38 the old length check started with the simplified exponents of a proposed dispersion argument. The new test starts one step earlier. Charge the number of outer choices, both physical Poisson factors, the entire normalization, the determinant norm, and each signed frequency and zero term separately. Reuse each occurrence of the same variable. Apply the calculation first at **.540**, with its simpler two-large-slot plan, and also at .553. The former suffices for one pair. Neither was a delivered prime distribution theorem from the earlier review.

* In [Smooth](Smooth.md), putting $h/r$ in one residue class instead of fixing two residues changes the norm exponent from $2\theta-1$ to $\theta-1$, and the zero determinant from $3\theta+s-m$ to $2\theta+s-m$. No extra independence of coefficients in the two free variables can be assumed. The direct calculation now verifies those facts, even on the wider .591 domain, without the earlier limit on $H/Q$. The two-residue control also meets the targeted bounds here. The change simplifies the proof. It is not evidence that the old estimate was false.
* For [Columns](Columns.md) and [OffDiagonal](OffDiagonal.md), the new test derives the exponents using the shared $Q$ in the count of records **and** the unrestricted zero determinant. All fifteen targets check on each of the two unmarked domains. This includes the short-variable packing at .540, the return to the actual modulus, the dual frequency restrictions and the three normalized costs. The checks discharge these algebraic assumptions in the proposed estimate. The congruence and norm arguments and the analytic input are separate. Lean checks the .540 costs and the earlier .553 arithmetic on the actual domain.
* In G35 it would have been tempting to substitute the same signed inequality for every marked test, on the evidence of the smooth calculation. On the declared three-factor envelope the second term fails. [The witness](ledger.txt) is a rational point of that envelope. It need not be realized by a cell. This rules out that uniform inference and leaves a separate application of Peng (22) to consider. The pilot also rejected a spare .01 exponent on the dual cutoff at the first attempt. With the actual .002 requirement there is room. The first program and its result preserve that development failure.

One more control concerns the restoration step. In units of $\log E_{.045}$, the loose bound $E_{.05}$ for the long norm has exponent **greater** than 2. Already at 2 the check fails to absorb a saving $-1/2$. The refined bound $E_{.04}$ has exponent below $1/4$, which passes. The reason one may make this change is the independent moment estimate in Columns. This control was entered after noticing the issue on paper. It is not counted as a discovery by the software.

## New application to an actual signed product

The independent [challenge cases](challenge-inputs.json) supplied a useful transformation beyond the new cost ledger. [G35](../g35/Packing.md) recognizes bins 4, 8, 9, 10, 11, 15 for an improvement to .560. For the reversed count the short prime in bin **14** has

```math
14/68-10^{-5}\le\nu\le15/68+10^{-5},\quad
 0\le\theta\le.019,\quad W_0=\nu-\theta-.000002 .
```

The old check $W_0\ge.187$ fails somewhere. It does not prove failure to pack. Set $\kappa=1399/1400$. Now

```math
.187\le W_0/\kappa\le .241,\qquad .5596/\kappa=.560.
```

Choose the designated labelled occurrence before all counting. Use a .5596 unmarked upper Rosser list on the other label in this reversed sum. Divide all its **log lengths** and $W_0$ by $\kappa$. Decreasing order, nonnegativity and the odd cubic inequalities are homogeneous, so these numbers are legal for the .560 proof. There is no claim that a prime raised to a nonintegral power is another prime. Use the old proof for real variables, returning the **same allocation of slots**, multiplied in length by $\kappa$. With $W=W_0/\kappa$, after dyadic enlargement and the short divisor this gives

```math
s\le\kappa W+.000001,\quad d\le .255668\kappa+.000001,\quad
 f\le(.3636-W)\kappa+.000005,\quad d+f\le(.560-W)\kappa+.000005.
```

The tests **rescaleWindow** and **rescaleBack** in [G39Costs](lean/G39Costs.lean) verify all G35 length budgets after return. The challenge log checks the same comparison with rationals. The notation $W$ in a returned inequality must refer to the scaled capacity. The price change in the ideal reversed model is $2/.553-2/.5596>0$ per unit mass of this newly eligible type.

Here is the finite premise of the transfer. For level .560 in millionths let $S=W,\ D=.255668,\ F=.3636-W,\ G=.560-W$ be the initial three capacities and the joint capacity of the last two, in real units. During packing $D+F-G=.059268$. Every next item, doubled, plus its predecessors is at most .560 by the odd tests. When either of the last capacities reaches or exceeds $G$, use it alone for the joint capacity and complete by the two-bin test. Until that switch an individual fitting placement also fits the shared capacity. When the remainder consists only of items at most .059268, both last capacities exceed this number until the switch. The ninth item is at most $.560/11$, so only the first eight need a plan.

The [independent covering program](../g35/verify_switch.py) subdivides $W$ in closed intervals of width .0005 and uses the smaller of each capacity across each interval. On a box for eight real decreasing lengths use order to raise the lower bounds. At odd $i$, $j<i$, a valid upper bound is $(.560-\sum_{a\le j}L_a)/(3+i-1-j)$, since the intervening predecessors are at least the current item. Round it upwards. Reject only empty boxes or failed necessary prefix tests on the lower bounds. If a full recursive search for a placement of those upper endpoints above the excess succeeds, this certifies the whole box. Otherwise bisect at an integral midpoint, allowing overlap and requiring both children. Width one without a certificate would fail the run. The two replays confirm the third window in 108 intervals and 17,562 recursion nodes, with 359 intervals and 79,257 nodes over all three windows. Thus the needed real packing is independently checkable without accepting an empirical grid.

The labelled [negative profile](bin14.txt) $(7,12,14,32)$ has no earlier eligible bin. Evaluation of the original signed table including the empty subset gives $-9337/10^6$. The interior point $(31/272,3/16,59/272,131/272)$ has total one. In coordinates $x_i=68\alpha_i-b_i$ the slice $\sum x_i=3$ of the unit cube has volume $1/6$ in the first three coordinates. Thus the saving concerns positive measure, even after allowing a neighborhood of the total 1. No actual prime tuple or new arbitrary-start conclusion is claimed from this fact. No previous price has been overwritten.
