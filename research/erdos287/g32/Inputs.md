# External inputs for the written argument

These are the specific published estimates used in the proof. The paper proof takes them as inputs. The Lean files do not import those results.

| Paper | Version | What is used |
|---|---|---|
| [Rosser and Schoenfeld, Approximate formulas for some functions of prime numbers](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=6) | Illinois J. Math. 6 (1962), 64–94, DOI 10.1215/ijm/1255631807 | The prime counting function is between $x/\log x$ and $(x/\log x)(1+1.5/\log x)$ in the range used for Forms. |
| [Thorner and Zaman, An explicit version of Bombieri's log-free density estimate and Sárközy's theorem for shifted primes](https://arxiv.org/pdf/2208.11123v4#page=4) | arXiv 2208.11123v4 | Lemma 2.3, Corollary 2.5, Theorem 2.6 for a possible single exceptional quadratic character and an effective separation from 1. Lemma 2.8 bounds the count of zeros. See Distribution §1 for parameters. |
| [Bennett, Martin, O'Bryant and Rechnitzer, Explicit bounds for primes in arithmetic progressions](https://arxiv.org/pdf/1802.00085v3#page=62) | arXiv 1802.00085v3 | Proposition 6.2 and §§2.1–2.2 covering the normalization and the two zero sums. Use the formula with the chosen height and $\delta$, without invoking an asymptotic remainder. |
| [Akbary and Hambrook, A variant of the Bombieri–Vinogradov theorem with explicit constants and applications](https://www.cs.uleth.ca/~akbary/EBVT-Final.pdf#page=2) | author PDF corresponding to arXiv 1309.2730v2 | Theorem 1.2 for a sum of absolute primitive character sums. Distribution §2 substitutes $2U$ for the modulus bound. |

The arithmetic geometry draws on [Peng](https://hexagonmath.org/pdf/2612.00039v1#page=3), version 1 on Hexagon. Forms constructs the tuple here in full. No published claim about the resolution of Erdős 287 is used as a hypothesis.
