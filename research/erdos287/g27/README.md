# G27 · A 38-interval proof for Erdős 287

[Lean proof](G27Portable.lean) · [Interval table](rows.txt) · [Checker](check.py) · [Recorded replay](checked.txt)

Let $1<n_1<\cdots<n_k=M$ be integers with $k\ge 2$ and
$\sum_{i=1}^k 1/n_i=1$. **Some two consecutive denominators differ by at least three** whenever

$$
U=5^{24}2^{16945}<M\le R=29\cdot1066001^{849}-1.
$$

[`Gap287.G27.orderedGap`](G27Portable.lean#L1230-L1256) proves this statement in Lean.
The file starts at $U+1$, immediately after the [earlier supplement](../day27/README.md).
Together with the earlier finite results this gives a continuous range through the
5,120-digit integer $R$. The file itself proves only the displayed interval.

Larger ranges have since been reported. [Sloan's day 29 report](https://github.com/sloan111/open-math-agents/blob/b02d7595d7f590ced9a4f750cbacb2d162cdbc01/research/erdos287/day29/report.md)
gives a 6,064-digit cutoff, using an earlier finite result for the statement about
reciprocal sums. [Vasil Zakiev's v1.4.0](https://github.com/wargoblin/erdos-287-lean/tree/v1.4.0)
covers all maxima through a 6,611-digit endpoint in
[`finite287Exact`](https://github.com/wargoblin/erdos-287-lean/blob/f675c6b0b19cce968dee177bf560ca7980c01ace/Lean/Erdos287.lean).
Neither is a dependency of G27. The unrestricted [Erdős problem 287](https://www.erdosproblems.com/287) remains open.

## Why a gap is forced

Suppose every gap is at most two. The list must meet every pair of neighbouring
integers between $m=n_1$ and $M$. The key is to keep a choice between several
denominators until we know which of them can fit in this same list.

For example, in the [first interval](G27Portable.lean#L716-L728) put $t=6632231^{750}$.
A prime next to $16t$ forces the list to contain $16t$. A divisibility test then
requires at least one of $t,2t,3t$. All three are below $m$. We never have to decide
which of those three a candidate would choose.

Each line of [the table](rows.txt) gives $p,e,a,b,K$. Set $t=p^e$, $z=at$ and
$Q=z+1$. The interval starts one above the preceding endpoint and ends at
$(K+1)t-1$. Here is the [argument for a single interval](G27Portable.lean#L619-L710).

1. **Locate the pair.** The certificate gives $Q\le M$ and $10M\le 27z$.
   The sum of all reciprocals from $z+1$ to $M$ is at most
   $\log(M/z)\le\log(2.7)<1$. Hence $m\le z$.
2. **Force $z$.** The number $Q$ is prime and $M<3Q$. Only $Q$ and $2Q$
   could contribute multiples of $Q$. Multiplying the sum by $2Q$ and reducing
   modulo $Q$ gives possible contributions $2$ and $1$. No nonempty selection
   sums to zero modulo $Q>4$. The pair $z,Q$ must therefore be met at $z$.
3. **Use all selected multiples together.** Let $J$ contain the indices $j$ for
   which $jt$ occurs. Then $a\in J$ and $J\subseteq\{1,\ldots,K\}$. For a common
   multiple $D$ of $1,\ldots,K$, [clearing denominators](G27Portable.lean#L97-L138)
   gives $p\mid\sum_{j\in J}D/j$. A [bitset](G27Portable.lean#L506-L610) starts with
   the residue $D/a$ and records the possible sums after including or skipping each
   other index above $b$. Zero is absent. Thus $J$ must contain some $j\le b$.
4. **Exclude those small multiples.** The list and its successors together cover
   every integer from $m$ to $M$, with combined reciprocal sum at most two.
   The [harmonic estimate](G27Portable.lean#L203-L244) implies $m>M/8$.
   Yet $8bt\le M$, so every required alternative $jt$ with $j\le b$ lies below $m$.

Lean checks the prime certificates, residue calculations and interval joins.
The method needs suitable primes in each interval. These 38 certificates give no
general guarantee of finding the next one.

## Reproduce the result

Run these commands from this directory on Linux with Python 3.10 or later.

```bash
sha256sum -c SHA256SUMS
python3 -IB check.py --sources-only
```

The quick check compares the table with the Lean file and recomputes interval
boundaries using integer arithmetic. Checking the proof itself requires Lean
4.33.1 and [the pinned Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474).
If you already followed the [project setup](../reproduction/README.md), run this
from that Lake checkout with `project` set to the absolute path of `research/erdos287`.

```bash
lake env python3 -IB "$project/g27/check.py"
```

For a standalone check, start here with Git and [Elan](https://github.com/leanprover/elan)
installed. Only Mathlib modules are imported.

```bash
g27="$PWD"
work="$(mktemp -d)"
git clone --filter=blob:none --no-checkout https://github.com/leanprover-community/mathlib4.git "$work/mathlib"
cd "$work/mathlib"
git checkout --detach 0df444a360eaa60ab8c11dca51a86af692955474
lake exe cache get
lake env python3 -IB "$g27/check.py"
```

The checker compiles a fresh copy with warnings treated as errors, runs
`leanchecker -v G27Portable` and imports the new module in a separate Lean process.
It compares the axiom reports for `extension`, `endpoints`, `missing`, `gap` and
`orderedGap`. The [recorded check](checked.txt) lists their dependencies.
Only `propext`, `Classical.choice` and `Quot.sound` are allowed. A successful run
ends with `PASS G27 kernel replay and five matching axiom reports`.

## Credit and licensing

By [@joewandy](https://github.com/joewandy) with OpenAI Codex. The modular test
builds on [Xuyang Peng's prime-power exclusion argument](https://hexagonmath.org/pdf/2612.00039v1).
The [source header](G27Portable.lean#L20-L48) describes the adaptations from the
earlier proofs and credits [@sloan111's reductions](https://github.com/lefttosolve2/open-math-agents/tree/ffebb1318fba23eb53bdfc17e93a91486048fb0e/reductions),
building on @marcusbuffett and David Rosa. See the [Apache 2.0 license](LICENSE)
and [Left to Solve notice](NOTICE-LTS).
