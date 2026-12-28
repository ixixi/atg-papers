# Manuscripts

The preprints share a single [Lean library](../ATG.lean). See the [formalization guide](../FORMALIZATION.md) for theorem statements, hypotheses and proof scope.

| ID | Topic | Status |
| --- | --- | --- |
| A | [Tensor minima, principal partitions and planar price gaps for labelled columns](A/tensor-minima-principal-partitions-and-planar-price-gaps-for-labelled-columns.pdf) · [TeX](A/tensor-minima-principal-partitions-and-planar-price-gaps-for-labelled-columns.tex) | Tensor minima determine the sizes and rank increments of positive principal blocks from finitely many samples. On the specified nearby rational realizations the planar price gap lies between 0.15a−5.8 and a/2 bits for integral a ≥ 39. The paper states the external spectral hypotheses used for attainment and planar prices. |
| B | [Dense induced paths in the Boolean lattice, clique covers and optimal cycle filtering](B/dense-induced-paths-in-the-boolean-lattice-clique-covers-and-optimal-cycle-filtering.pdf) · [TeX](B/dense-induced-paths-in-the-boolean-lattice-clique-covers-and-optimal-cycle-filtering.tex) | Dense induced paths and cycles in adjacent Boolean levels yield the coefficient 1/2 of the second term in the edge clique cover numbers of path and cycle complements. The same construction gives optimal success probabilities up to constant factors for uniform cycles from positive path laws, including logarithmic sample budgets. |
| DE | [A four-digit threshold for two-term transformations and exact scheduling on projective lines](DE/a-four-digit-threshold-for-two-term-transformations-and-exact-scheduling-on-projective-lines.pdf) · [TeX](DE/a-four-digit-threshold-for-two-term-transformations-and-exact-scheduling-on-projective-lines.tex) | Two terms transform four digits of inequivalent four-point configurations with eight copies. Five or more digits exclude every nonzero finite catalyst with the stated separation of maps. Integral balances on lines can be scheduled exactly, and the optimal rate is attained at finite multiplicity with or without a depth bound. |
| C | First-order asymptotics for dense bipartite graphs | Candidate for a separate paper or a section of B |
| F | Congruence approximation and Smith factors across cuts | Pending comparison with prior work |

To rebuild a preprint, run the following command three times in its directory to resolve references. The TeX source includes the figures and bibliography.

```sh
pdflatex -no-shell-escape -halt-on-error -file-line-error ./*.tex
```
