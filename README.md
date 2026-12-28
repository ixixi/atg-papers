# ATG papers

Three [preprints](papers/README.md) share one Lean 4 library. The [formalization guide](FORMALIZATION.md) links their mathematical statements, assumptions and scope to the corresponding definitions and proofs. Use tag [v1.0.0](https://github.com/ixixi/atg-papers/tree/v1.0.0) for the three preprints, their Lean proofs and the finite certificates. AI systems contributed candidate arguments, drafting, Lean formalization and checks.

- [Tensor minima, sharp recovery of principal blocks and planar price gaps](papers/A/tensor-minima-sharp-recovery-of-principal-blocks-and-planar-price-gaps.pdf) · [TeX](papers/A/tensor-minima-sharp-recovery-of-principal-blocks-and-planar-price-gaps.tex)
- [Dense induced paths in the Boolean lattice, the second term for clique covers and optimal cycle filtering](papers/B/dense-induced-paths-in-the-boolean-lattice-the-second-term-for-clique-covers-and-optimal-cycle-filtering.pdf) · [TeX](papers/B/dense-induced-paths-in-the-boolean-lattice-the-second-term-for-clique-covers-and-optimal-cycle-filtering.tex)
- [A four-digit threshold for two-term transformations and exact scheduling on projective lines](papers/DE/a-four-digit-threshold-for-two-term-transformations-and-exact-scheduling-on-projective-lines.pdf) · [TeX](papers/DE/a-four-digit-threshold-for-two-term-transformations-and-exact-scheduling-on-projective-lines.tex)

## Checking the Lean project

The [toolchain](lean-toolchain) selects Lean 4.37.1. The [Lake manifest](lake-manifest.json) pins Mathlib and the other dependencies. From the repository root at tag [v1.0.0](https://github.com/ixixi/atg-papers/tree/v1.0.0), with Lean and Lake available, run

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
