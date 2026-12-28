# Manuscripts

The preprints share a single [Lean library](../ATG.lean). See the [formalization guide](../FORMALIZATION.md) for theorem statements, hypotheses and open steps.

| ID | Topic | Status |
| --- | --- | --- |
| A | [Matroid minima and gaps between realizations for tensor prices of labelled columns](A/matroid-minima-and-gaps-between-realizations-for-tensor-prices-of-labelled-columns.pdf) · [TeX](A/matroid-minima-and-gaps-between-realizations-for-tensor-prices-of-labelled-columns.tex) | For duplicated column labels the minimum equals the maximum of a power sum on the matroid base polytope. At exponent 2/3 the gap in bits between the specified nearby rational realizations exceeds 0.15a−5.8 and is at most a/2 for a ≥ 39. Lean uses the listed spectral inputs as hypotheses. |
| B | [Optimal local filtering and uniform cycles from independent path samples](B/optimal-local-filtering-and-uniform-cycles-from-independent-path-samples.pdf) · [TeX](B/optimal-local-filtering-and-uniform-cycles-from-independent-path-samples.tex) | Local filtering for a common target has a least-majorant formula and multiplies for independent instances. For uniform cycles from positive path laws the paper determines the order of the sample overhead and the success exponent with or without a logarithmic budget. For 128 edges the minimum is nine samples. At equal pendant masses at least as large as the middle mass, the same construction maximizes success. |
| DE | [A four-digit threshold and sharp line rates for two-term transformations of projective configurations](DE/a-four-digit-threshold-and-sharp-line-rates-for-two-term-transformations-of-projective-configurations.pdf) · [TeX](DE/a-four-digit-threshold-and-sharp-line-rates-for-two-term-transformations-of-projective-configurations.tex) | Two terms transform four digits of inequivalent projective configurations with eight copies. Five or more digits exclude every nonzero finite catalyst with the stated separation of maps. On the specified six-letter grid, three stages first allow unit rate and five first reach 721/715. |
| C | First-order asymptotics for dense bipartite graphs | Candidate for a separate paper or a section of B |
| F | Congruence approximation and Smith factors across cuts | Pending comparison with prior work |

To rebuild a preprint, run the following command three times in its directory to resolve references. The TeX source includes the figures and bibliography.

```sh
pdflatex -no-shell-escape -halt-on-error -file-line-error ./*.tex
```
