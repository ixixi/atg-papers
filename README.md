# ATG papers

Three [preprints](papers/README.md) share one Lean 4 library. The [formalization guide](FORMALIZATION.md) links their mathematical statements, assumptions and scope to the corresponding definitions and proofs.

- [Tensor price gaps between nearby realizations of uniform oriented matroids](papers/A/tensor-price-gaps-between-nearby-realizations-of-uniform-oriented-matroids.pdf) · [TeX](papers/A/tensor-price-gaps-between-nearby-realizations-of-uniform-oriented-matroids.tex)
- [Optimal endpoint filtering for a fixed target law](papers/B/optimal-endpoint-filtering-for-a-fixed-target-law.pdf) · [TeX](papers/B/optimal-endpoint-filtering-for-a-fixed-target-law.tex)
- [A four-digit threshold for two-term transformations of projective configurations](papers/DE/a-four-digit-threshold-for-two-term-transformations-of-projective-configurations.pdf) · [TeX](papers/DE/a-four-digit-threshold-for-two-term-transformations-of-projective-configurations.tex)

## Checking the Lean project

The [toolchain](lean-toolchain) selects Lean 4.37.1. The [Lake manifest](lake-manifest.json) pins Mathlib and the other dependencies. Run these commands from the repository root in an environment with Lean and Lake installed.

```sh
lake build ATG
lake env lean -DautoImplicit=false -DwarningAsError=true checks/Verify.lean
```

[ATG.lean](ATG.lean) is the library entry point. The audit checks types, prints definitions and proof terms, and reports axiom dependencies.
