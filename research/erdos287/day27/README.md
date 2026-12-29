# Erdős 287 · Extend the finite range in one Lean file

[Proof](ExtendDay27.lean) · [Sloan's day 27 report](https://github.com/sloan111/open-math-agents/blob/7fbeb53179d1302af6659661c4100a7bb89911c4/research/erdos287/day27/report.md) · [Full proof collection](https://github.com/joewandy/open-math-agents/tree/4022b2bdc603b18e8375714306ed6c6645cea940/research/erdos287)

Can distinct integers greater than one have reciprocals summing to one while every successive gap is at most two? Write $B$ for the largest denominator. **This file rules out such a set for every $B$ in the closed interval from $X$ to $U$.** The full conjecture remains open.

$$
X=\left\lfloor\frac{1053741\cdot 2^{16970}}{1000000}\right\rfloor,
\qquad U=5^{24}\cdot2^{16945},
\qquad 1685762288 < U/X < 1685762289.
$$

Sloan calls the first endpoint $U$ in his report. Here $X$ denotes that 5,109-digit endpoint and $U$ denotes the 5,118-digit extension. The ratio compares the two lower cutoffs. The extension leaves an enormous interval between the new lower cutoff and the upper theorem.

## What to reuse

The four entry points are in `Gap287.Day27`. They use only Mathlib.

- `gap` proves that two consecutive members of any such finite set differ by at least three. Its hypotheses are just the stated bounds on $B$, a set of integers in $[2,B]$ containing $B$, and reciprocal sum one.
- `extension` gives one consecutive pair that every admissible choice must miss at each maximum in the interval. The pair works for every allowed left endpoint.
- `ratio` proves both strict inequalities above using integer arithmetic.
- `middle_iff` shows that [Sloan's bounded integer problem H2](https://github.com/lefttosolve2/open-math-agents/blob/ffebb1318fba23eb53bdfc17e93a91486048fb0e/reductions/Erdos287.erdos_287.R1.H2.R3.H3.R2.H2.R1.lean#L31-L44) with $X<B$ is equivalent to the same problem with $U<B$. Every other condition, including the upper cutoff, stays fixed. The equivalence leaves the case $B>U$ to be proved.

These are direct checks of the extension. They require no earlier finite certificate or proof for large denominators. To use the file in a separate project, import `ExtendDay27`. Some names overlap with the [full collection](https://github.com/joewandy/open-math-agents/blob/4022b2bdc603b18e8375714306ed6c6645cea940/research/erdos287/CREDITS.md), so use one copy of the arithmetic lemmas.

## Why the pair is missing

A set whose successive gaps are at most two must meet every consecutive pair between its endpoints. Each of our 24 overlapping intervals supplies a pair $x,x+1$. The sum of **all** reciprocals after $x$ through $B$ is less than one. A candidate with reciprocal sum one must therefore start at or before $x$. Both positions matter.

For each position, a prime factor forces a divisibility condition on the denominators divisible by that prime. The [complement argument](https://github.com/joewandy/open-math-agents/blob/4022b2bdc603b18e8375714306ed6c6645cea940/research/erdos287/new-ranges/README.md) multiplies the sum of selected weights by the sum of unused weights. Every term now uses two different indices. Their common divisors are small enough to force extra divisibility. A short certificate shows that any nonempty admissible selection would produce a multiple of $P$ strictly between zero and $P$, where $P$ is the divisor given by the certificate. This excludes both positions.

The first interval uses [Sloan's final pair](https://github.com/sloan111/open-math-agents/blob/cc705481dd87ac689b74a6c1aa26f9a39122944b/research/erdos287/day27/certificate.txt) with the cofactor cap increased to 14,050. The next 23 intervals each multiply the upper endpoint by $5/2$. Their pairs have the form $14p^{367},14p^{367}+1$.

## Check the proof

Use Lean 4.33.1 and [Mathlib at the tested revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). In a Linux shell with Elan and that Mathlib project already built, run the following from the directory containing this file. Set `project` to the project's absolute path.

```bash
sha256sum -c SHA256SUMS
proof="$PWD/ExtendDay27.lean"
cd "$project"
lake env lean -j1 -s65536 -DautoImplicit=false -DrelaxedAutoImplicit=false -DElab.async=false "$proof"
```

Lean prints the four axiom reports. The expected dependencies are `propext`, `Classical.choice` and `Quot.sound` or a subset. The optional file `match/MatchDay27.lean` checks the equivalence directly against the accepted declaration for readers who have built the four upstream reductions in `match/ancestors.sha256`. Only the first file is needed for the result.

By [@joewandy](https://github.com/joewandy) with OpenAI Codex. This extract reorganises previously published proofs and adds the comparison with H2. Credit to @sloan111 for the endpoint data, the reductions and the adapted clearing lemmas, building on @marcusbuffett and David Rosa. See the source header, [license](LICENSE) and [upstream notice](NOTICE-LTS).
