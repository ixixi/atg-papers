# Manuscripts

The preprints share a single [Lean library](../ATG.lean). See the [formalization guide](../FORMALIZATION.md) for theorem statements, hypotheses and open steps.

| ID | Topic | Status |
| --- | --- | --- |
| A | [Sparse rational realizations and tensor prices under perturbation](A/sparse-rational-realizations-and-tensor-prices-under-perturbation.pdf) · [TeX](A/sparse-rational-realizations-and-tensor-prices-under-perturbation.tex) | A common low-price realization, a conditional transfer theorem and a conditional Walsh bound. Separation for all planar systems remains open in the preprint. |
| B | [Sharp path selection and uniform cycles in bipartite edge laws](B/sharp-path-selection-and-uniform-cycles-in-bipartite-edge-laws.pdf) · [TeX](B/sharp-path-selection-and-uniform-cycles-in-bipartite-edge-laws.tex) | An optimal path selection and the extraction of uniform cycles. The comparison with planar prices remains open in the preprint. |
| DE | [Two-term transformations of four projective points in three and five digits](DE/two-term-transformations-of-four-projective-points-in-three-and-five-digits.pdf) · [TeX](DE/two-term-transformations-of-four-projective-points-in-three-and-five-digits.tex) | A three-digit construction and an obstruction from five digits on, with separate digit maps. |
| C | First-order asymptotics for dense bipartite graphs | Candidate for a separate paper or a section of B |
| F | Congruence approximation and Smith factors across cuts | Pending comparison with prior work |

To rebuild a preprint, run the following command three times in its directory to resolve references. The TeX source includes the figures and bibliography.

```sh
pdflatex -no-shell-escape -halt-on-error -file-line-error ./*.tex
```
