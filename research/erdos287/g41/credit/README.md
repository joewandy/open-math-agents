# Can fractional credit force an omitted pair for Erdős 287?

**The 0.086 bound is open.** Giving a group one unit and dividing it among its prime hits is optimal. A paper calculation using the one-prime estimates gives a lower bound of 0.06917 per hit on the original progression. A stronger finite model clears 0.086 under a conditional independence assumption that is unavailable for the actual integers. A new signed score reduces the remaining question to how strongly a group’s score is associated with containing a prime.

## What changed

At every argument each of 11 groups receives one unit to share. Only prime hits earn credit. A group with five prime hits can pay 0.2 to each. No arrangement of the shares increases the total above one. An empty group pays zero. With the original weights, the best total payment is therefore the weighted count of occupied groups. The denominator counts **every** prime hit with its full weight. The arguments, groups and weights cannot be selected again after seeing the results.

* [Lean proof](formal/README.md). If the average reaches 0.086, the total exceeds three times the sample mass. The [exact margin](rw/share.rw) is at least 0.0099399 under the stated assumptions. Some argument then has four occupied groups. Two of these must be separated by 3 through 8 positions, giving the G41 gap and the conditional reduction for Sloan's H2 on its sampling grid. Lean also proves that 0.086 is equivalent to a corrected second moment bound. The five [dependency checks](formal/checked.txt) passed in a fresh 30-module build. The harmonic, prime and credit estimates remain explicit inputs to the gap proof.
* [Short square](Square.md). On the real progression, a divisor square for a second label bounds the average number of candidates in the group of a prime hit. Keeping every value without prime factors through the power 0.34 gives at least 0.06917 per hit under the paper estimates. One sufficient improvement would be to show that at least 101/5200 of weighted hits are the only prime in their group. The finite counterexample makes this fraction smaller than 1/20000. This leaves the singleton bound on the actual sample open.
* [Adaptive tests](Models.md). Exact distributions show why short divisor counts can miss clustering. Testing products of two longer observations changes the answer in a restricted family of models. The exact certificates and the assumptions linking those tests to the model are given separately. The initial [pigeonhole suggestion](rw/back.rw) from theorem discovery supplied no arithmetic estimate.
* [Averaging and worst cases](Family.md). At fixed legal shifts, every admissible intercept and wheel class gives the same main term for a prime and compatible short marks. Merging the samples preserves the dependence between the other values once the prime is specified. An improved inequality for a worst possible triple still fails at the stated pilot inputs.
* [Score from factor sizes](Score.md). The 21-slot calculation suggested a signed rule for actual integers. A separate exact calculation bounds its continuous negative contribution by 0.01639621. The paper transfer gives a cost below 0.0165 per weighted hit. A sufficient remaining estimate is that the excess score in occupied groups is at most 0.042 per weighted hit. This is an upper bound to prove, with no measured value for the arithmetic sample.

See [the investigation of the .042 inequality](../bias/README.md) for the sharper one-label bounds, the conditional Lean comparison and the unresolved test on simultaneous labels.

## Next decisive test

Control the score on the groups selected by their prime hits at the **same integer**, keeping the identity `c_i T_i − c_j T_j = h_i − h_j`. The [score target](Score.md) and the [corrected moment](formal/Occupancy.lean) are alternative routes. A model assuming independent factor profiles after observing the occupied groups skips the main difficulty. If seeking separation alone, the geometric criterion in [G41Credit.lean](formal/G41Credit.lean) only needs a payment strictly above three times the sample mass. A separated pair can also exist where the average credit is smaller.

The earlier [signed residual route](../alternate/README.md) still has its own open estimate of 0.325 times the predicted count. The fractional route does not use it. Neither route is ready for submission. Removal of the exceptional-character assumption is a paper argument requiring review and formalization. This investigation concerns only the upper cutoff. It leaves the original proof, the middle interval and G42 unchanged.

## Reproduce

Run from the research checkout with the pinned offline workers installed.

```sh
bash g41/credit/checks/check.sh
bash g41/credit/formal/check.sh
```

The first driver checks the saved exact witnesses and integral, regenerates the dual coefficients and reruns both rounding seeds. All comparisons matched in the recorded run. The second checks the Lean proofs as described in [the formal guide](formal/README.md). The exploratory grid searches can be reproduced separately with the following commands. Only the listed sizes completed.

```sh
bash g41/wide.sh - 17 21 25 27 < g41/credit/checks/stages.py
bash g41/wide.sh - --wide 20 22 24 26 < g41/credit/checks/stages.py
```
