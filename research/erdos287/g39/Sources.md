# Scope of the comparison on 31 December 2026

These comparisons discuss applicability to a prime value in a reduced progression. They are historical observations from the G39 investigation.

| Source | Inspected conclusion and decision |
|---|---|
| [Peng v1, §5](https://hexagonmath.org/pdf/2612.00039v1#page=10) | Theorem 5.1 allows independent auxiliary labels. For the 26-group choice its main level is .54 and the auxiliary level is 1/1600. The fixed class is 1. Its geometry, fixed parameter and condition (8) are additional restrictions. G38 uses .553004, .019 and different classes. Even using .54 for the long factor would leave the short factor, auxiliary range, fixed class and starting conditions to prove. Use the decomposition and prove the changed cases separately. |
| [Peng's Lean sources](https://github.com/Galuisss/erdos-287-lean/tree/5c8d4de04cfcc78f4fe458a526186930c3f3a6ef) and [signed block](https://github.com/Galuisss/erdos-287-lean/blob/5c8d4de04cfcc78f4fe458a526186930c3f3a6ef/Erdos287/ClassicalDI/CorrectedBound/ClassicalSource.lean#L84) | The checked remote HEAD was this commit. The repository treats the 145-group result. Use only the signed spectral inequality before the numerical threshold. Its hypotheses are on the lengths, the spectral argument and the divisor bound. The final theorem has a much larger starting point. Inspecting the statement does not rebuild the project. |
| [Zheng v1, Theorem 1.1](https://arxiv.org/pdf/2512.22798v1#page=2) | At .019 the main exponent is strictly below .5. The theorem uses one integer auxiliary class and one integer main class with restricted size, with different coefficient hypotheses. CRT within each modulus cannot produce the required common choice across all pairs of moduli. |
| [Pascadi v2, Theorem 1.3](https://arxiv.org/pdf/2505.00653v2#page=2) | The exponents 5/8 and 3/5 are available with specific weights at a fixed nonzero residue. The tests here may select different roots at the same prime in two different moduli. One fixed residue cannot do this, and a logarithmic estimate with unspecified constant is also insufficient at a prescribed cap. |
| [Li v2, Theorem 1.1](https://arxiv.org/pdf/2611.29075v2) | A decomposition into factors improves available ranges for a fixed integer residue. The auxiliary labels and effective threshold are still required. |
| [Pouly v1, Theorems 1.1–1.2](https://hexagonmath.org/pdf/2612.09806v1) | The starting sequence counts ordered factorizations. The exponents near one half and restrictions on prime factors do not furnish the required estimate for the von Mangoldt weight. |
| [Lewulis v1](https://arxiv.org/pdf/2610.41113v1) | A variational basis for obtaining hits addresses the first moment. Our test requires the location of two hits in the same sample. A larger first moment alone cannot make that implication. |

The inspection used [Peng v1](https://hexagonmath.org/2612.00039v1). It does not establish priority or exclude other results.

## Fingerprints of the PDF files inspected

| Document | SHA-256 |
|---|---|
| Peng | 4539cd7a020dcd498ed8d6c4b0d6f53327f957b6a409e32ae028e4b9e2785915 |
| Zheng | 4c0c262be45a5e9aef81d7dc6934638dbaf8bbfe66840f9c4d8eba42fead1d3f |
| Pascadi | 41b245da964447b1e303004b5cad8c777eb036e763fb94485d81d02206cdc2e6 |
| Li | 5fbfe6a61b67dbf3e6af909aa8add2671dfab36d76385a6f8d72971c0b168ac1 |
| Pouly | e3031fa27bdac8255ecfb19bee3ac10af69c2771e65020963bcd6a68286037e4 |
| Lewulis | 5947655785f0869d7a37ae3fa89d1dd65f04873706c56ed14e4d44988b02fa3f |
| Bordignon, Johnston and Starichkova v6 | 8f0cc00f2ca74e5420e72495be87920d0183df1e9eff70fccdae9f74f20145a5 |
| Thorner and Zaman v4 | 64c02753b55698f64625d3c84721303fa61fea7120bca993ffcd907456a104c6 |
| Bennett, Martin, O'Bryant and Rechnitzer v3 | e51f8b8f63486c2259efe076d367504f08dda0fe9e99dc35bf36de544ffc0601 |
| Akbary and Hambrook arXiv v2 | 797bac5529cfacba249ffe367ca665304fca53f45b0ee17068b9dd13d58da32a |
