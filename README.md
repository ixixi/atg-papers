# ATG papers

Three [preprints](papers/README.md) share one Lean 4 library. The [formalization guide](FORMALIZATION.md) links their mathematical statements, assumptions and scope to the corresponding definitions and proofs. Use the repository revision whose TeX and PDF match the preprint. AI systems contributed candidate arguments, drafting, Lean formalization and checks.

- [Tensor minima, principal partitions and planar price gaps for labelled columns](papers/A/tensor-minima-principal-partitions-and-planar-price-gaps-for-labelled-columns.pdf) · [TeX](papers/A/tensor-minima-principal-partitions-and-planar-price-gaps-for-labelled-columns.tex)
- [Dense induced paths in the Boolean lattice, clique covers and optimal cycle filtering](papers/B/dense-induced-paths-in-the-boolean-lattice-clique-covers-and-optimal-cycle-filtering.pdf) · [TeX](papers/B/dense-induced-paths-in-the-boolean-lattice-clique-covers-and-optimal-cycle-filtering.tex)
- [A four-digit threshold for two-term transformations and exact scheduling on projective lines](papers/DE/a-four-digit-threshold-for-two-term-transformations-and-exact-scheduling-on-projective-lines.pdf) · [TeX](papers/DE/a-four-digit-threshold-for-two-term-transformations-and-exact-scheduling-on-projective-lines.tex)

## Checking the Lean project

The [toolchain](lean-toolchain) selects Lean 4.37.1. The [Lake manifest](lake-manifest.json) pins Mathlib and the other dependencies. Run these commands from the repository root in an environment with Lean and Lake installed.

```sh
lake build ATG
lake env lean -DautoImplicit=false -DwarningAsError=true checks/Verify.lean
```

[ATG.lean](ATG.lean) is the library entry point. The audit checks types, prints definitions and proof terms, and reports axiom dependencies.
