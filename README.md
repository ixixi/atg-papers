# ATG papers

The [manuscripts](papers/README.md) share one Lean 4 library. The [formalization guide](FORMALIZATION.md) links their statements and assumptions to the definitions and proofs. AI systems contributed mathematical arguments, drafting, Lean formalization and checks.

## Three preprints at v1.0.1

Tag [v1.0.1](https://github.com/ixixi/atg-papers/tree/v1.0.1) fixes the following three preprints, their Lean proofs and finite certificates.

- [Tensor minima, sharp recovery of principal blocks and planar price gaps](papers/A/tensor-minima-sharp-recovery-of-principal-blocks-and-planar-price-gaps.pdf) · [TeX](papers/A/tensor-minima-sharp-recovery-of-principal-blocks-and-planar-price-gaps.tex)
- [Dense induced paths in the Boolean lattice, the second term for clique covers and optimal cycle filtering](papers/B/dense-induced-paths-in-the-boolean-lattice-the-second-term-for-clique-covers-and-optimal-cycle-filtering.pdf) · [TeX](papers/B/dense-induced-paths-in-the-boolean-lattice-the-second-term-for-clique-covers-and-optimal-cycle-filtering.tex)
- [A four-digit threshold for two-term transformations and exact scheduling on projective lines](papers/DE/a-four-digit-threshold-for-two-term-transformations-and-exact-scheduling-on-projective-lines.pdf) · [TeX](papers/DE/a-four-digit-threshold-for-two-term-transformations-and-exact-scheduling-on-projective-lines.tex)

## Additional preprints

These two papers and their proofs are included on this branch after v1.0.1.

- [Graph prices](papers/README.md#graph-prices)
- [Projective configurations](papers/README.md#projective-configurations)

## Checking the Lean project

The [toolchain](lean-toolchain) selects Lean 4.37.1. The [Lake manifest](lake-manifest.json) pins Mathlib and the other dependencies. From the repository root of the revision you wish to check, with Lean and Lake available, run

~~~sh
lake exe cache get ATG.lean
lake build ATG
lake env lean -DautoImplicit=false -DwarningAsError=true checks/Verify.lean
~~~

The first command fetches cached Mathlib dependencies for [ATG.lean](ATG.lean). The [audit](checks/Verify.lean) checks types, prints definitions and proof terms, and reports axiom dependencies. The [verification workflow](.github/workflows/verify.yml) also checks these reports against the allowed axioms in the formalization guide.

## Checking the finite tables independently

With Python 3.10 or later, run

~~~sh
python3 checks/DE/verify.py
~~~

The [checker](checks/DE/verify.py) uses only the standard library to verify the seven tables of schedules and weights in [the JSON certificates](checks/DE/certificates.json). It can run without Lean. The proofs of the general transformation and scheduling theorems are in the Lean library.

## Selected statements for Palomar

The comparison modules on this branch use the proofs in v1.0.1. Each row has its own [Comparator](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md) configuration and metadata. The [formalization guide](FORMALIZATION.md) covers the broader library.

| Paper | Compared results | Files |
| --- | --- | --- |
| A | Tensor lower bound, attainment under the explicit quantum functional hypotheses, and sharp recovery of positive principal blocks. The existence of the functional is external. The recovery results use no such input. | [Challenge](ATGReview/A/Challenge.lean) · [Solution](ATGReview/A/Solution.lean) · [Configuration](ATGReview/A/comparator.json) · [Metadata](ATGReview/A/formalization.yaml) |
| B | Dense induced paths and cycles, the shift in the disjointness graph and the second term in edge clique covers of path and cycle complements. The selection ends before the filtering results. | [Challenge](ATGReview/B/Challenge.lean) · [Solution](ATGReview/B/Solution.lean) · [Configuration](ATGReview/B/comparator.json) · [Metadata](ATGReview/B/formalization.yaml) |
| DE | The four-digit construction, the shared-index equivalence and bounds on multiplicities with and without a returned catalyst. The four-digit case with one copy and no catalyst remains open. | [Challenge](ATGReview/DE/Challenge.lean) · [Solution](ATGReview/DE/Solution.lean) · [Configuration](ATGReview/DE/comparator.json) · [Metadata](ATGReview/DE/formalization.yaml) |

Each Challenge imports only Mathlib and states the selected theorems with deliberate proof placeholders. Each Solution imports the underlying proofs independently and supplies the proofs of those statements. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The default `ATG` target and its audit import neither comparison module.

On a revision containing these files, run `lake build ATGReview` to compile all three pairs. The [manual preflight workflow](.github/workflows/palomar-preflight.yml) runs Palomar's full mechanical preflight separately for each pair at the selected commit. Editorial review and registration are separate steps.

Yuri Odagiri directed the research and maintains the project. AI systems generated most of the work. Separate AI agents reviewed the preprints and their correspondence with the Lean library. Yuri Odagiri checked and understood parts of the work. Only AI agents reviewed the Lean code.

## Licenses

The code is available under the [Apache License 2.0](LICENSE). The three preprints and their TeX sources are available under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).
