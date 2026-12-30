# G26 reading guide

[Return to the results](README.md). The source review on 29 December 2026 identified potentially reusable declarations. No external proof was rebuilt or imported into the Erdős 287 project during this review.

## Sloan

[Day 27 report, 27–28 December](https://github.com/sloan111/open-math-agents/blob/7fbeb53179d1302af6659661c4100a7bb89911c4/research/erdos287/day27/report.md#what-a-linear-contact-certificate-can-miss) at revision `7fbeb53179d1302af6659661c4100a7bb89911c4`.

On 7 through 40, membership at 11, 22 and 33 has to be all zero or all one in the single test modulo 11. A mixture of two inadmissible patterns can mimic the three individual frequencies at lower mean mass. One disagreement penalty recovers the correct minimum in the example. The paper proposition for non-interlacing rows concerns distributions and additive cost under specified matching conditions. General overlapping rows and the exact-sum requirement still need an argument. See also [Sloan's comparison with the alternative reduction](https://github.com/sloan111/open-math-agents/blob/7fbeb53179d1302af6659661c4100a7bb89911c4/research/erdos287/day27/report.md#the-two-branches-of-the-reduction).

## Arithmetic tensor geometry

The source for the comparisons below is openai/math at revision 0364b3e06d1c3b91010358658966a9ae79491f15.

* [Euclidean geometry in the asymptotic spectrum of tensors](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/README.md) describes the cost assigned to a common label at several sites.
* [Arithmetic tensor geometry](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Arithmetic-tensor-geometry-December-11-2026/README.md) connects that geometry with simultaneous approximation using ordinary size and divisibility.
* [Simultaneous adelic comparison](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/README.md) is relevant on paper. The [Lean scope for family 385](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/385.md) explicitly excludes this paper's main result.
* [Tokuhiro Eto, arXiv 2612.39031v1](https://arxiv.org/abs/2612.39031v1), 23 December. Start with the introduction and the synthesis in section 9.4 and Figure 10. Track which estimates remain uniform as the tensor power grows and which construction is specific to the application.
* [Synthetic arithmetic cohomology I](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/README.md) was the other possible reference in the discussion. No direct application to this question was identified.

## Lean components

| Source | What to verify for this application |
|---|---|
| [FlexPrice.val_le_of_res](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Basic.lean#L100-L106) | Show that the selected subtable really comes from allowed local maps under the specified layout. |
| [Price.val_shared](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Sum.lean#L111-L117) | For a diagonal tensor, the assigned value is the width of the locations times the natural logarithm of the number of labels. A zero width gives no lower bound. |
| [ColdPrice.height](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Height/Spec.lean#L22-L33) | This is a property. It asks for a nonzero integral tensor and strictly cheaper approximants with quantitative error at each selected finite place for unbounded powers. Identify a functional possessing the required property. |
| [ABC.HeightPrice.Menu and HasPrice](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ABC/HeightPrice/Spec.lean#L21-L38) and [exists_price](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ABC/HeightPrice/Close.lean#L3-L10) | The abc proof imports extended RH modules. Its particular existence theorem supplies a menu inequality and a product formula for one functional. Check all size, width, approximation and error hypotheses before using it. Do not silently substitute a different functional. |
| [ABC.Cost.leftInverse_detect](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ABC/Cost/ProbeRank.lean#L20-L41) and [ABC.Witt.WEnergy](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ABC/Witt/Energy.lean) | Optional linear algebra and weighted degree bounds for digit operations. Neither establishes an opposing estimate on this tensor. |

The [OpenAI toolchain](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/lean-toolchain) is Lean 4.34.1. [Our G25 verification](../PROGRESS.md) uses Lean 4.33.1. Establish a viable inequality before addressing dependencies. Keep the source revisions, attribution and verification status separate. A proposed transfer is still unverified even if the upstream declaration compiles.
