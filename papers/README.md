# Manuscripts

**Lean 4 formalization.** Every theorem, lemma, proposition and corollary in the five preprints (A, B, DE, Graphs and Cancellation) has a Lean proof under its stated hypotheses. No external theorem is assumed without proof. The [checks](../README.md#checking-the-lean-project) cover all transitive dependencies and report no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

The preprints share a [Lean 4 library](../ATG.lean). The [formalization guide](../FORMALIZATION.md) links the statements and their hypotheses to the proofs, including the [construction of a planar system for graph prices](../checks/Graphs/README.md).

[Paper A v1.1.1](https://hexagonmath.org/abs/2612.10399v2) revises [Hexagon 2612.10399v1](https://hexagonmath.org/abs/2612.10399v1) and has [additional checks](../checks/A/README.md). Tag [v1.0.1](https://github.com/ixixi/atg-papers/tree/v1.0.1) preserves the earlier sources.

| ID | Topic | Status |
| --- | --- | --- |
| A | [Tensor minima, sharp recovery of principal blocks and planar price gaps](A/tensor-minima-sharp-recovery-of-principal-blocks-and-planar-price-gaps.pdf) · [Overview](A/README.md) · [TeX](A/tensor-minima-sharp-recovery-of-principal-blocks-and-planar-price-gaps.tex) | Any 2k distinct exact samples of the tensor minimum recover up to k positive principal blocks. This count is sharp for fixed rational positions, while one explicit real position handles all finite lists. We determine the exact size threshold for each rational position. In version 1.1.1, the paper constructs the singleton quantum functional and computes the Walsh rectangle value by moving two shared labels. For each integer a ≥ 39 one rational pencil gives a gap greater than 0.15a−5.8 and at most a/2 bits at every nonzero complex parameter. The infimum after perturbation may use any nonempty family of spectral systems paired with ordered unit equilateral triangles. Even the two planar prices can be chosen independently. |
| B | [Dense induced paths in the Boolean lattice, the second term for clique covers and optimal cycle filtering](B/dense-induced-paths-in-the-boolean-lattice-the-second-term-for-clique-covers-and-optimal-cycle-filtering.pdf) · [Overview](B/README.md) · [TeX](B/dense-induced-paths-in-the-boolean-lattice-the-second-term-for-clique-covers-and-optimal-cycle-filtering.tex) | Dense induced paths answer both of Ning’s questions. For the bipartite disjointness graph we prove w(k+c) ≥ 2 binom(2k,k)+1 for every k ≥ 0 and c ≥ 127, and for k ≥ 500 and c ≥ 120. For complements of paths and cycles, the second term in the edge clique cover number is (log₂ log₂ N)/2 up to bounded error. The normalized optimal probability of filtering a path law to a uniform cycle has recurrent drops under a rational ratio of the pendant log masses or a strictly binding sample budget. |
| DE | [A four-digit threshold for two-term transformations and exact scheduling on projective lines](DE/a-four-digit-threshold-for-two-term-transformations-and-exact-scheduling-on-projective-lines.pdf) · [Overview](DE/README.md) · [TeX](DE/a-four-digit-threshold-for-two-term-transformations-and-exact-scheduling-on-projective-lines.tex) | Two terms transform four digits of inequivalent four-point configurations with every shared label dimension q ≥ 2. From n ≥ 5 digits onward, the output and input multiplicities satisfy 64p ≤ 63q even with a nonzero finite catalyst under the stated separation of maps. Integer losses and a flow test characterize scheduling on lines. The best output count at fixed input eventually follows an exact recurrence. |
| C | First-order asymptotics for dense bipartite graphs | Included in [Graph prices](#graph-prices) below |
| F | Congruence approximation and Smith factors across cuts | Pending comparison with prior work |

To rebuild a preprint, run the following command three times in its directory to resolve references. The TeX source includes the figures and bibliography.

```sh
pdflatex -no-shell-escape -halt-on-error -file-line-error ./*.tex
```

## Graph prices

[Equality and sharp information bounds for bipartite graph tensor prices](Graphs/graph-prices.pdf) · [Overview](Graphs/README.md) · [TeX](Graphs/graph-prices.tex) · [Lean guide](../FORMALIZATION.md#graphs-equality-and-sharp-information-bounds-for-bipartite-graph-tensor-prices)

The results hold for every compatible spectral system and ordered unit equilateral triangle. One such pair works for all graphs and laws. For a fixed pair the excess of the type price over the entropy score vanishes exactly when the endpoints are conditionally independent given their support component. Its optimal bound by a multiple of the remaining mutual information has coefficient 1/4300 < α ≤ 1/2. A limit on a three-edge path determines α. An even cycle gives the explicit lower bound. For a graph with M > 0 edges the entropy maximum is exact precisely for complete bipartite components and isolated vertices. Otherwise the gap exceeds 1/(12500 M^(7/3)). For dispersed missing pairs, the first-order loss per unit missing density is 1/2 − α at every aspect ratio. The converse assumes α < 1/2 and vanishing missing density.

## Projective configurations

[Catalyst cancellation and GHZ divisibility for projective configurations](Cancellation/projective-cancellation.pdf) · [Overview](Cancellation/README.md) · [TeX](Cancellation/projective-cancellation.tex) · [Lean guide](../FORMALIZATION.md#cancellation-catalyst-cancellation-and-ghz-divisibility-for-projective-configurations)

For labelled tensors of nonzero columns, every nonzero catalyst cancels under invertible local maps over any field, including repeated points and lists that do not span. A proper complex degeneration between simple records of equal column rank increases the number of column components. For each integer m ≥ 2, one pair of simple spanning configurations admits a one-term degeneration with a q-dimensional GHZ catalyst exactly at the positive multiples of m. The paper also treats catalysts with no nontrivial central projection under a conciseness hypothesis and recovers the factors in products of configurations on lines.
