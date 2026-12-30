# G29 · Five intervals for Erdős problem 287

[Lean theorem](lean/G29Audit.lean#L54-L70) · [Proof guide](Theorem.md) · [Late starts](Flexibility.md) · [Failed approaches](Tests.md) · [Replay output](checked.txt)

Let $1<n_1<\cdots<n_k=M$ be integers with reciprocal sum one. **Some consecutive denominators differ by at least three** whenever the maximum $M$ lies in any of the following intervals.

* The open interval $6170d<M<14561d$, where $d=1+2675\cdot 2^{17000}\operatorname{lcm}(1,\ldots,320)$.
* The four closed intervals $2^n\le M\le \lfloor2718281828\cdot2^n/10^9\rfloor$ for $n=19937,21701,23209,44497$.

[`Gap287.G29.result`](lean/G29Audit.lean#L66-L70) proves this in Lean for the original ordered sums. The proof locates two consecutive missing integers **inside** the span of any such list. In the first interval it combines overlapping ranges of forbidden multiples of nearby primes. In the other four, a power of two and the prime just below it are both impossible.

A separate [written construction](Flexibility.md) gives many maxima here that admit a list starting at or above $M/3$. This explains why the gap result can matter even when the first denominator can be chosen quite large. The construction and the count use [G28's endpoint argument](../g28/Optimal.md) and [return theorem](../g28/d/Return.md). They require mathematical review. Lean checks the gap theorem independently and proves the numerical share implications **given** bounds on exceptional counts.

## Comparison with other certificates

[Sloan's day 29 work](https://github.com/sloan111/open-math-agents/tree/b02d7595d7f590ced9a4f750cbacb2d162cdbc01/research/erdos287/day29) reports a 6,064-digit endpoint, using earlier finite work for exact sums. [Vasil Zakiev's v1.4.0](https://github.com/wargoblin/erdos-287-lean/tree/v1.4.0) reaches a 6,611-digit endpoint in [`finite287Exact`](https://github.com/wargoblin/erdos-287-lean/blob/f675c6b0b19cce968dee177bf560ca7980c01ace/Lean/Erdos287.lean). The replay below uses neither certificate.

| Interval | Overlap |
|---|---|
| $6170d<M<14561d$ | Both continuous ranges cover it. It contains the [earlier G24 interval](../new-ranges/Contacts.md#four-actual-primes-in-the-middle). |
| $n=19937$ | Both continuous ranges cover it. |
| $n=21701$ | Zakiev's continuous range covers it. |
| $n=23209$ | Most of it was already covered by [G23](../middle-range/README.md#three-further-closed-intervals-for-exact-sums), through $\lfloor2718\cdot 2^n/1000\rfloor$. |
| $n=44497$ | It lies beyond the two cited continuous endpoints. There are gaps between the intervals in this proof. |

G29 supplies no new continuous endpoint. The [historical counts](Theorem.md#historical-comparison-with-g23-g24-and-g27) compare only with the named earlier results in this project. In particular, the share near 49.41% uses **all integers** strictly between the G27 endpoint and $12196d$. It does not measure the remaining work on [the unrestricted problem](https://www.erdosproblems.com/287). No priority claim is made.

## Reproduction

This directory contains the full local Lean dependency closure and the inputs for the Python checks. Use Python 3.12 on Linux as an ordinary user. No third-party Python packages are needed. From this directory run either command without Lean.

```bash
python3 -IB check.py --sources-only
python3 -IB check.py --controls-only
```

The first verifies [22 input hashes](SHA256SUMS) and local import order. The second also regenerates [the row certificates](lean/G29Rows.lean) and [the Lucas–Lehmer certificates](lean/G29Prime.lean), checks both byte for byte and compares four exact arithmetic outputs.

| Control | What it checks |
|---|---|
| [audit.py](controls/audit.py) | Constants, interval arithmetic, the denominator of each share, illustrative families and compatibility of prescribed sites. |
| [test.py](controls/test.py) | Whole-row choices at 1129, the 1879 example and small factors spoiling the attempted lifts. |
| [extra.py](controls/extra.py) | The necessary modular test on the eight relevant [G27 contacts](controls/links.txt) over 168 subintervals. The input is a copy of [G27's table](../g27/rows.txt). |
| [caps.py](controls/caps.py) | Successful and unsuccessful certificate searches at selected cofactor limits. |

### Lean replay

The proof uses Lean `4.33.1` and [Mathlib `0df444a`](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). The [pinned Formal Conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) supplies the Lake environment. Only Mathlib imports and local sources are used. With Git and [Elan](https://github.com/leanprover/elan) installed, start in the G29 directory and prepare the dependencies in a separate directory.

```bash
g29="$PWD"
work="$(mktemp -d)"
git clone --filter=blob:none --no-checkout \
  https://github.com/google-deepmind/formal-conjectures.git "$work/formal"
cd "$work/formal"
git checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake exe cache get
lake env lean --version
```

In that Lake environment, run the full [checker](check.py). With a prepared installation, set `g29` to this directory's absolute path first.

```bash
lake env python3 -IB "$g29/check.py"
```

Use `--proof-only` to skip the Python controls. The checker creates an empty temporary build directory, compiles each module with warnings treated as errors and runs `leanchecker -v` on each. In the temporary copy of [CubicPrime](lean/CubicPrime.lean) it exposes the two private theorems `digits_spec` and `low_digit` by name for inspection from another module. Proof bodies stay unchanged. A fresh import of `G29Audit` checks 80 named axiom reports again and adds `Gap287.window`, giving 12 kernel replays in total. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The checker trusts the installed toolchain and Mathlib. The [recorded run](checked.txt) used an offline, non-root container with one CPU and 4 GiB of memory.

## Attribution

[The project credits](../CREDITS.md) describe the earlier work and its sources. [CubicPrime](lean/CubicPrime.lean#L13-L14) adapts the modular powering and order argument from Sloan's earlier prefix certificate. The proof reuses the project's G23 and G24 arithmetic, including the [complementary row test](lean/Complement.lean). See the [Apache 2.0 license](LICENSE) and [upstream notice](NOTICE-LTS).
