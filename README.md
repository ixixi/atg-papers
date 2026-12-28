# ATG papers

Three [working drafts](papers/README.md) on arithmetic tensor geometry share one Lean 4 library. Each draft includes an English manuscript and a matching PDF. The [formalization guide](FORMALIZATION.md) links the precise results, assumptions and limitations to Lean declarations. The drafts are still under development.

## Checking the Lean project

The [toolchain](lean-toolchain) selects Lean 4.37.1. The [Lake manifest](lake-manifest.json) pins Mathlib and the other dependencies. Run these commands from the repository root in an environment with Lean and Lake installed.

```sh
lake build ATG
lake env lean -DautoImplicit=false -DwarningAsError=true checks/Verify.lean
```

[ATG.lean](ATG.lean) is the library entry point. The audit checks types, prints definitions and proof terms, and reports axiom dependencies.
