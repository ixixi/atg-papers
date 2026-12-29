# Manuscripts

The preprints at tag [v1.0.1](https://github.com/ixixi/atg-papers/tree/v1.0.1) share a single [Lean library](../ATG.lean). See the [formalization guide](../FORMALIZATION.md) for theorem statements, hypotheses and proof scope.

| ID | Topic | Status |
| --- | --- | --- |
| A | [Tensor minima, sharp recovery of principal blocks and planar price gaps](A/tensor-minima-sharp-recovery-of-principal-blocks-and-planar-price-gaps.pdf) · [TeX](A/tensor-minima-sharp-recovery-of-principal-blocks-and-planar-price-gaps.tex) | Any 2k distinct exact samples of the tensor minimum recover up to k positive principal blocks. This count is sharp for fixed rational positions, while one explicit real position handles all finite lists. We determine the exact size threshold for each rational position. With the stated spectral inputs the planar price gap on nearby rational realizations lies between 0.15a−5.8 and a/2 bits for integral a ≥ 39. |
| B | [Dense induced paths in the Boolean lattice, the second term for clique covers and optimal cycle filtering](B/dense-induced-paths-in-the-boolean-lattice-the-second-term-for-clique-covers-and-optimal-cycle-filtering.pdf) · [TeX](B/dense-induced-paths-in-the-boolean-lattice-the-second-term-for-clique-covers-and-optimal-cycle-filtering.tex) | Dense induced paths answer both of Ning’s questions. For the bipartite disjointness graph we prove w(k+c) ≥ 2 binom(2k,k)+1 for every k ≥ 0 and c ≥ 127, and for k ≥ 500 and c ≥ 120. For complements of paths and cycles, the second term in the edge clique cover number is (log₂ log₂ N)/2 up to bounded error. The normalized optimal probability of filtering a path law to a uniform cycle has recurrent drops under a rational ratio of the pendant log masses or a strictly binding sample budget. |
| DE | [A four-digit threshold for two-term transformations and exact scheduling on projective lines](DE/a-four-digit-threshold-for-two-term-transformations-and-exact-scheduling-on-projective-lines.pdf) · [TeX](DE/a-four-digit-threshold-for-two-term-transformations-and-exact-scheduling-on-projective-lines.tex) | Two terms transform four digits of inequivalent four-point configurations with every shared label dimension q ≥ 2. From n ≥ 5 digits onward, the output and input multiplicities satisfy 64p ≤ 63q even with a nonzero finite catalyst under the stated separation of maps. Integer losses and a flow test characterize scheduling on lines. The best output count at fixed input eventually follows an exact recurrence. |
| C | First-order asymptotics for dense bipartite graphs | Candidate for a separate paper or a section of B |
| F | Congruence approximation and Smith factors across cuts | Pending comparison with prior work |

To rebuild a preprint, run the following command three times in its directory to resolve references. The TeX source includes the figures and bibliography.

```sh
pdflatex -no-shell-escape -halt-on-error -file-line-error ./*.tex
```

## Graph prices

[Equality and near-completeness for bipartite graph tensor prices](Graphs/graph-prices.pdf) · [TeX](Graphs/graph-prices.tex) · [Lean guide](../FORMALIZATION.md#graphs-equality-and-near-completeness-for-bipartite-graph-tensor-prices)

This preprint develops the dense graph topic listed as C above together with the equality problem. It follows the three papers at v1.0.1. Under the stated planar spectral assumptions, the entropy lower bound is exact precisely for unions of complete bipartite components and isolated vertices. A three-edge limit determines the best mutual information coefficient over all finite laws. For sufficiently dispersed missing pairs the loss has a first-order formula at every aspect ratio. The converse also assumes positive loss coefficient and vanishing missing fraction.

## Projective configurations

[Catalyst cancellation for projective configurations](Cancellation/projective-cancellation.pdf) · [TeX](Cancellation/projective-cancellation.tex) · [Lean guide](../FORMALIZATION.md#cancellation-catalyst-cancellation-for-projective-configurations)

For two simple spanning configurations of the same size in a complex projective space, local equivalence of their labelled tensors after adjoining any fixed nonzero finite-dimensional catalyst is equivalent to projective equivalence. Every grouped leg allows arbitrary mixing. The same criterion holds for limits of single local images when the two column matroids have equally many connected components. Products of configurations on lines with at least three points per digit recover all digit types and their multiplicities.
