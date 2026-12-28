# Manuscripts

The preprints share a single [Lean library](../ATG.lean). See the [formalization guide](../FORMALIZATION.md) for theorem statements, hypotheses and open steps.

| ID | Topic | Status |
| --- | --- | --- |
| A | [Tensor price gaps between nearby realizations of uniform oriented matroids](A/tensor-price-gaps-between-nearby-realizations-of-uniform-oriented-matroids.pdf) · [TeX](A/tensor-price-gaps-between-nearby-realizations-of-uniform-oriented-matroids.tex) | Two-sided bounds on a growing price gap between nearby rational realizations of the same uniform oriented matroid. Lean assumes the specified consequences of the cited spectral theorems. |
| B | [Optimal endpoint filtering for a fixed target law](B/optimal-endpoint-filtering-for-a-fixed-target-law.pdf) · [TeX](B/optimal-endpoint-filtering-for-a-fixed-target-law.tex) | For each finite binary tree of compatible splits with a common target, a pair of endpoint tests attains the same success probability. Applications give sharp filtering probabilities for a path and labelled cycles. The application to tensor prices remains open. |
| DE | [A four-digit threshold for two-term transformations of projective configurations](DE/a-four-digit-threshold-for-two-term-transformations-of-projective-configurations.pdf) · [TeX](DE/a-four-digit-threshold-for-two-term-transformations-of-projective-configurations.tex) | For two inequivalent four-point configurations and separate digit and catalyst maps, two terms suffice at four digits with eight copies. From five digits on, every nonzero finite catalyst fails. The optimal gain for line operations on the specified grid is 721/715. |
| C | First-order asymptotics for dense bipartite graphs | Candidate for a separate paper or a section of B |
| F | Congruence approximation and Smith factors across cuts | Pending comparison with prior work |

To rebuild a preprint, run the following command three times in its directory to resolve references. The TeX source includes the figures and bibliography.

```sh
pdflatex -no-shell-escape -halt-on-error -file-line-error ./*.tex
```
