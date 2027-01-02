# Tensor minima, sharp recovery of principal blocks and planar price gaps

[Paper v1.1.1](papers/A/tensor-minima-sharp-recovery-of-principal-blocks-and-planar-price-gaps.pdf) · [TeX](papers/A/tensor-minima-sharp-recovery-of-principal-blocks-and-planar-price-gaps.tex) · [Hexagon](https://hexagonmath.org/abs/2612.10399v2) · [Zenodo](https://doi.org/10.5281/zenodo.25847475) · [Formalization guide](FORMALIZATION.md)

Four independent columns and eight parallel nonzero columns both give a tensor minimum of $4$ at label weight $2/3$. **Why is eight the first collision?** The minimum depends on the sizes and rank increments of the positive principal blocks of the column matroid. Its values at selected weights recover these integers. A different question arises when the evaluation must extend to the Euclidean plane. Even arbitrarily close rational matrices with the same signs of all maximal minors can have widely separated planar prices.

This is the Lean 4 project for [Paper A](papers/A/README.md). It contains the proofs of all results in the [published version](https://github.com/ixixi/atg-papers/tree/7cb26d851bb8e768c9686876e9272e948de99a4d), including the construction of the singleton quantum functional and the existence of a compatible spectral system. The PDF and TeX are unchanged. Here one Lake project builds the proofs, their dependencies and the comparison modules.

## Comparator selection

The [Challenge](ATGReview/A/Challenge.lean) states the selected results using only Mathlib. The [Solution](ATGReview/A/Solution.lean) proves them from the library. The [configuration](ATGReview/A/comparator.json) lists the declarations in `ATGReview.A`. The [metadata](ATGReview/A/formalization.yaml) gives the hypotheses, source locations and scope of each comparison.

For a finite complex matrix $Z$ with columns $z_j$, put $T_Z=\sum_j e_j\otimes e_j\otimes z_j$. Consider evaluations that are monotone under independent linear maps, additive on direct sums, multiplicative on grouped products and equal to $q^{1-s}$ on a label of size $q$ shared by the first two factors, with $0<s<1$. If a positive principal block has size $m$ and rank increment $r$, it contributes $m(r/m)^s$ to the minimum on $T_Z$. Write $G_Z(s)$ for the sum of these contributions.

| Result | Compared declarations |
| --- | --- |
| Sections 2 and 5.1. All optimizing distributions on bases have the same inclusion probabilities, called loads. The positive load levels give the blocks. The continuous curve counts nonzero columns at zero and gives the rank at one. | `optimal_loads`, `principal_blocks`, `sample_curve` |
| Theorem 1.1 and Appendix A. Every admissible evaluation gives at least $G_Z(s)$. The [singleton quantum functional](ATG/A/CVZ/Existence.lean) attains it for every nonnegative split of $1-s$. This value also maximizes the sum of the $s$-th powers of the loads on the base polytope. | `tensor_lower`, `singleton_data`, `tensor_minimum` |
| Theorem 1.2(i). Any $2k$ distinct exact samples in $[0,1]$ determine up to $k$ positive blocks. With unbounded list size, fewer fixed rational positions admit rational counterexamples. Each known endpoint counts once. | `real_positions`, `rational_positions`, `rational_lists`, `rational_collision`, `endpoints` |
| Theorem 1.2(ii). At each reduced rational position in $(0,1)$ there is a [sharp size bound](papers/A/README.md#the-arithmetic-of-a-sample) and a matching pair of rational examples. At $s=1/3$ the data are determined through seven columns per list. | `sharp_size`, `first_collision`, `third_sample` |
| Theorem 1.2(iii). A single position works for all finite lists outside a countable exceptional set. The proof gives an explicit irrational position in $(0,1)$. | `generic_position`, `explicit_position` |
| Theorem 1.3. Compatible spectral systems exist. A single rational pencil in each stated dimension separates prices for all nonempty families of placements, and for independently chosen placements before and after perturbation. | `planar_gap` |

Samples recover the block sizes and rank increments in decreasing order of density. They omit label names and the number of zero columns. The numerical formula extends to all real positions. Its interpretation as a tensor minimum uses interior positions. Recovery assumes exact values.

### The planar gap

A placement consists of a compatible spectral system on the entire plane and an ordered unit equilateral triangle. The binary wire costs its length. At every finite set of at least two distinct sites a single scaled spectral point must give the prices for all tensors, including after grouping legs and inserting trivial legs.

For each integer $a\ge39$, there are rational matrices $A,V$ with $2^{64a}$ rows and $2^{65a}$ columns satisfying the following bounds. For every nonzero complex $t$, take the infimum of the prices at $A+tV$ over any nonempty family of placements. Subtract the supremum at $A$ over all local evaluations at label weight $2/3$, where neither multiplicativity nor extension to the plane is required. The difference lies in $(0.15a-5.8,a/2]$ bits. The same bounds hold for the difference of two independently chosen planar prices. At $a=64$ the difference exceeds five bits.

The matrix $A$ is uniform. For every seminorm and every positive tolerance, a short real segment starting at $A$ preserves the strict signs of all ordered maximal minors and stays within that tolerance. At every sufficiently small positive rational parameter the matrix is rational and uniform and has the same equal-weight quantum price as $A$. The [placement proof](ATG/A/Planar/Existence.lean) uses OpenAI’s [spectral plane theorem](vendor/oai/OAI/LinearAlgebra/SpectralBooks/EveryField.lean) over the complex numbers.

## Checking the project

From the project root, with the [Lean 4.35.0 toolchain](lean-toolchain) and [pinned dependencies](lake-manifest.json), run

~~~sh
lake exe cache get
lake build ATG
lake build ATGReview.A.Challenge ATGReview.A.Solution
~~~

The [library](ATG.lean) and its [three audit files](checks/A/README.md) import neither comparison module. The only deliberate proof placeholders are in the Challenge. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Credits and licenses

YURI ODAGIRI directed the research and maintains this formalization. AI systems generated most of the manuscript and code. OpenAI Codex developed proofs, drafted and revised the paper, and prepared the Lean implementation and comparison. Separate agents reviewed the manuscript against the proof library before this comparison was prepared. ChatGPT and Claude gave feedback on the original version. YURI ODAGIRI checked and understood parts of the work. Only AI agents reviewed the Lean code.

The original code is under [Apache 2.0](LICENSE). The preprint and its TeX source are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The [third-party sources](vendor/README.md) retain their own licenses and attributions.
