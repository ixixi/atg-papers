# Manuscripts

The following topics share a single [Lean library](../ATG.lean). The grouping is provisional. Each manuscript will have a self-contained English source file and a matching PDF under `papers/<id>/`.

| ID | Topic | Status |
| --- | --- | --- |
| A | Planar tensor functionals on realizations of an oriented matroid | First planned paper |
| B | Equality of planar and quantum functionals for bipartite graphs | Planned |
| DE | Catalytic cancellation and transformations of projective configurations | Joint paper planned |
| C | First-order asymptotics for dense bipartite graphs | Candidate for a separate paper or a section of B |
| F | Congruence approximation and Smith factors across cuts | Pending comparison with prior work |

For a completed manuscript, run the following command three times in its directory to resolve references. The TeX source includes the figures and bibliography.

```sh
pdflatex -no-shell-escape -halt-on-error -file-line-error main.tex
```
