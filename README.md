# ATG papers

Three [preprints](papers/README.md) share one Lean 4 library. The [formalization guide](FORMALIZATION.md) links their mathematical statements, assumptions and scope to the corresponding definitions and proofs.

- [Matroid minima and gaps between realizations for tensor prices of labelled columns](papers/A/matroid-minima-and-gaps-between-realizations-for-tensor-prices-of-labelled-columns.pdf) · [TeX](papers/A/matroid-minima-and-gaps-between-realizations-for-tensor-prices-of-labelled-columns.tex)
- [Optimal local filtering and uniform cycles from independent path samples](papers/B/optimal-local-filtering-and-uniform-cycles-from-independent-path-samples.pdf) · [TeX](papers/B/optimal-local-filtering-and-uniform-cycles-from-independent-path-samples.tex)
- [A four-digit threshold and sharp line rates for two-term transformations of projective configurations](papers/DE/a-four-digit-threshold-and-sharp-line-rates-for-two-term-transformations-of-projective-configurations.pdf) · [TeX](papers/DE/a-four-digit-threshold-and-sharp-line-rates-for-two-term-transformations-of-projective-configurations.tex)

## Checking the Lean project

The [toolchain](lean-toolchain) selects Lean 4.37.1. The [Lake manifest](lake-manifest.json) pins Mathlib and the other dependencies. Run these commands from the repository root in an environment with Lean and Lake installed.

```sh
lake build ATG
lake env lean -DautoImplicit=false -DwarningAsError=true checks/Verify.lean
```

[ATG.lean](ATG.lean) is the library entry point. The audit checks types, prints definitions and proof terms, and reports axiom dependencies.
