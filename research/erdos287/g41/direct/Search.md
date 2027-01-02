# Discovery, failed tests and reproducibility

## Research Workspace

The earlier G41b [comparison](../bias/Separation.md) showed why a direct argument for separation could bypass the earlier .042 test. Using $H=11t$ and the same averaging for $O$ and $J$ gives $O/H\ge H/J=t/\mathcal E C^2$. In the repaired comparison the second moment is below 24 even after its total variation allowance, hence $O/H>3.187/24>.13279$. The sharper calculation there gives .1353. This concerns that comparison only.

We inspected the representation plans and boards for g41-bias-payment-v1 and g41-share-groups-v1. The theorem and backward searches for second moments did not supply an arithmetic estimate. A packing comparison gave a weaker occupancy limit than three. The following records distinguish arithmetic from proposed inputs.

| Source | Check | Result |
|---|---|---|
| g41-share-groups-v1 | [Refine](rw/mask.rw), [second candidate](rw/triple.rw), [full assignment](rw/validated.rw) | Groups 9, 0, 1 conflict because of 9 and 1. Groups 9, 10, 0 are a feasible triple in the finite selection problem. There is no integer reconstruction here. |
| [g41-direct-thresholds-v1](rw/thresholds.json) | [Bounds](rw/thresholds.rw) | The three coarser budgets imply the intended scalar thresholds under the displayed hypotheses. |
| [g41-direct-missing-v1](rw/missing.json) | [Control](rw/missing.rw) | Allowing a larger joint term loses the scalar implication. This is no counterexample on the progression. |
| [g41-direct-combined-v1](rw/combined.json) | [Bounds](rw/combined.rw) | The signed costs, the two proposed means and the shortage condition give their separate implications. |
| [g41-direct-pairs-v1](rw/pairs.json) | [Bounds](rw/pairs.rw) | The two proposed composite second moments contradict failure with the stated lower bounds, one row at a time. |

These are archived exploratory calls. Affine checks certify the consequences of declared inputs. [Lean](formal/README.md) checks the sample identities, implications and dependencies. The underlying analytic estimates and the missing joint bounds remain separate.

## How the coefficients were chosen

[search.py](checks/search.py) uses a floating linear program with the mark costs from [ideal.py](../price/ideal.py). It fixes the empty coefficient at one, charges for upper or lower estimates according to sign and charges 4.22 for the integrated negative part. The dual variables suggest coefficients which are rounded to multiples of $10^{-8}$. The scan tried grids with 24, 36, 42, 48, 56, 60, 72, 84 and 65 intervals. Multiple thresholds on smaller grids gave no decisive gain. The saved search reproduces the selected 65-bin table with 150 nonzero coefficients among 202 candidates. Profiles with no candidate bin have score one. They incur zero negative cost and are omitted in the fit. The [fit log](checks/search.txt) only estimates the price. Its absolute volume omits the survival multiplier. The integer calculation uses every profile and includes that multiplier.

The [directed calculation](checks/coupled.py) uses the rounded coefficients regardless of the quality or optimality of the fit. A separate [cross-check](checks/independent.py) uses direct numerical convolution and the Eulerian recurrence for slice volumes. Its [output](checks/independent.txt) agrees with the enclosures, without certifying the analytic inputs.

## Attempts at the remaining estimate

[The four-factor calculation](four/README.md) found that the individual upper charge already exceeds the direct budget. Changing the clipping threshold or using smooth powers did not control the larger products. This led to reassembling the sum in [Coupled](Coupled.md).

[The diagnostic programs](checks/pilots.py) and [results](checks/pilots.txt) test several further proposals. All use floating arithmetic and approximate costs. They do not produce verified upper or lower bounds on the common progression.

* A first attempt to minimize the mixed composite contribution gave a value numerically indistinguishable from zero on lengths two and three in the relaxed problem. The all-length optimization was stopped without a reliable optimum. We changed to testing feasibility. The program allows an arbitrary nonnegative partner distribution with each composite profile bounded by 4.22 times its upper integral. It tests a prime coefficient of at least 3.41 and a composite contribution at most .7, using a cutoff for tiny masses. With 216 mark tests it finds a feasible allocation with full contribution near .507 and restricted contribution near .336. Enlarging to 908 tests or using a hypothetical level .51 still permitted violations of the .728 target. An earlier smaller extension with 830 tests gave the same qualitative result. Such allocations need not be consistent across different choices of anchor or arise at common integers.
* We next sought an upper bound on a second composite partner given the first. The program alternates optimization with adding violated profile constraints, including all observable bins at budget .474 and the same roughness cutoff. The single-partner upper estimates cost about 4.229 and 4.258 before multiplying by the respective first-partner masses. This exceeds the desired 6.44 and 7.86 after multiplication. The [invisible semiprime example](Pairs.md) explains a loss in a narrower family. The numerical search does not establish a best possible cost.
* For the shortage test we tried a divisor approximation $G$ to the per-label composite score $F$. In an optimistic calculation take $t=35.083426/11$, use profile measure $W$ with prime mass one, let $h=6-tW[G]$, and grant ideal distinct-label second moments. Then a test price is
\[
 tW[(G-F)_+] + \tfrac12(h+\sqrt{h^2+tW[G^2]}).
\]
It comes from paying the overestimate first and using Cauchy on the absolute value of six minus the group sum. The search uses midpoints of volume enclosures, truncation, smoothing and level .56. Its final prices were about 1.86 on all composites and 2.26 on lengths two and three, above .908 even in this diagnostic. This level and these ideal moments are unavailable as inputs here.

[The separate model](model/README.md) uses rational inequalities on the continuous law, preserving all single-label masses and testing the 150 chosen whole marks under conditioning. The first calibration used .473. It was refitted and checked at .474 to match the actual estimate. It still permits prime groups confined to a consecutive triple. Exact equality of all the tested moments would rule out this particular construction.

## Reproduction

Run from the research checkout with the pinned workers installed.

    bash g41/direct/checks/check.sh | cmp - g41/direct/checks/replayed.txt

The checks use the read-only, non-root workers in [wide.sh](../wide.sh) and [box.sh](../../g27/box.sh) with networking disabled. The script compares the arithmetic, searches and fresh Lean closure against the saved evidence. It does not start a scheduler, use a paid service or rerun the original joint library verification. The RW records can be inspected using the source IDs above with the representations board command.
