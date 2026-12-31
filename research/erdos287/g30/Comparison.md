# Which conclusions depend on previous work?

The G30 claims concern **the fixed set of positions**, the width of exceptions, and the information needed to combine tests. This comparison is limited to the identified sources. It does not establish priority. The pinned inputs include the source and version identifiers.

## Finite range

The [full comparison](Frontier.md) gives the literal statements and the arithmetic. Both the [Sloan day 29 report](https://github.com/sloan111/open-math-agents/blob/b02d7595d7f590ced9a4f750cbacb2d162cdbc01/research/erdos287/day29/report.md) and [Zakiev v1.4.0](https://github.com/wargoblin/erdos-287-lean/blob/f675c6b0b19cce968dee177bf560ca7980c01ace/Lean/Erdos287.lean) cover the entire old lower interval for the original gap question. At 13:41 UTC on 30 December 2026 the two public branch heads still agreed with those pins. Sloan also gives the revised upper cutoff. G30 uses the same last row as Zakiev, makes the transfer to the relaxed integer test explicit and independently checks the numerical tables. No additional prime pair is claimed.

## Choice of positions versus number of misses

For a fixed maximum, how many pairs must every list miss somewhere? [Sloan day 27](https://github.com/sloan111/open-math-agents/blob/7fbeb53179d1302af6659661c4100a7bb89911c4/research/erdos287/day27/report.md#L125-L176) already gives a large simultaneous count asymptotically. [G28](../g28/Comparison.md) treats the attainable maximum and the number of misses separately and includes the comparison with Allen. G30 does not determine this minimum for each prescribed maximum.

The [G30 optimization](Cost.md) reverses the order of choice. Pick positions **before** learning the maximum or the list. Charge for every position, including across different maxima, and prove a lower bound even if no prime certificates are required. Disjoint spans of real sums from [Croot](https://arxiv.org/pdf/math/9904181v1#page=1) provide the latter comparison. The upper argument uses [Maynard's Theorem 3.4](https://arxiv.org/pdf/1405.2593v2#page=3) and a separate guaranteed step, with the [DCYYSOFT count](https://github.com/DCYYSOFT/sparse-egyptian-fractions/blob/0964ee1cf75efcac0d87a03d198fbb22aceb18ad/erdos-287/large-denominator-gaps/LargeGaps/Conclusion.lean) for many disjoint pairs.

The effective window starts with [Wankang Chen's preprint](https://aixiv.online/html/2612.03514v2) and the [G22 placement and component argument](../g22/windows/README.md). The G22 analysis already bounded the failure width for a single obstruction. Here the coarser grid permits a **fixed family throughout each good cell**. [Count](Count.md) adapts the shorter interval and extracts disjoint pairs at the same distance. [Sharp](Sharp.md) gives the cost on the remaining runs and the matching obstruction for an idealized geometric implication. For the compact groups in that proof we use only groups serving some cap in $[U/D,U]$. In particular $z_{\max}+1\le U$, so $e z_{\min}<Kp,Kq$ for the arithmetic caps of every member. No extrapolation of a group lying wholly above the window is needed.

## Residue coverage and the common numerator

**The order of growth for all primes is already present in Pengcheng Chen's work.** The comparison in [Lift](Lift.md) with the earlier [capacity paper, Theorems 1.3 and 1.4](https://hexagonmath.org/pdf/2611.01225v1#page=2) should be read together with this closer comparison.

Let $b(x)$ count the least height giving at least $x$ distinct rational subset sums. Write $\log_j$ for iterated logarithms. In the notation of [Recursive Entropy, Theorems 1.1 and 1.5](https://hexagonmath.org/pdf/2611.01291v1#page=4), $C_j(x)$ is the product of the iterated logarithms starting at index $j$ down to a fixed cutoff. Since $C_4(\log p)=C_5(p)$, equation (6) gives

```math
\log p\, b(\log p)\asymp
 \frac{\log p\,\log_2p\,\log_3p}{C_5(p)} .
```

Theorem 1.5 already has this upper order for every sufficiently large prime, with bounded real mass. Its [Lemma 10.2 and equation (42)](https://hexagonmath.org/pdf/2611.01291v1#page=20) lift a shared grid using full residue coverage on the retained auxiliary rows. Restricting its choice of numerator to a narrower fixed interior band is possible once the grid has enough points. The broad idea of retaining a common rational target and the existence of bounded-mass representations both have this precedent.

The distinction in G30 is the **input to the lift**. At height just above $b(x)$, the ordinary subsets in [Theorem 1.2](https://hexagonmath.org/pdf/2611.01291v1#page=3) may omit residues on every retained row. Instead of requiring full coverage there, the proof chooses a single numerator in the target progression that avoids all omitted sets, then completes its exact remaining fraction. The stated height is $(1+\epsilon)\log p\, b(\log p)$ for any fixed $\epsilon>0$. This is an upper bound in that normalization. There is no matching lower constant here. The downstream [tail version](Lift.md#a-tail-with-arbitrary-protected-decisions) retains prescribed decisions under additional moving-window and reserve hypotheses. That property is what the coverage argument needs.

## Several prime rows

The [two larger examples and even-deletion restoration](https://github.com/sloan111/open-math-agents/blob/b02d7595d7f590ced9a4f750cbacb2d162cdbc01/research/erdos287/day29/report.md) come from Sloan. G30 reproduces the examples using the same G27 membership bits and checks a deletion bound in Lean under an explicit repair premise. [Panel](Panel.md) compares Sloan's effective protection of many sites to the eventual smaller sufficient row length obtained from the tail estimate. Near its own threshold the latter may protect fewer sites. None of these repairs preserves the exact selected mass automatically.
