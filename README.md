# ATG papers

A collection of papers on arithmetic tensor geometry with one shared Lean 4 library. The [manuscript index](papers/README.md) lists the planned topics. No preprints or original formal results are available yet.

## Checking the Lean project

The [toolchain](lean-toolchain) selects Lean 4.37.1. The [Lake manifest](lake-manifest.json) pins Mathlib and the other dependencies. Run these commands from the repository root in an environment with Lean and Lake installed.

```sh
lake build ATG
lake env lean -DautoImplicit=false -DwarningAsError=true checks/Verify.lean
```

[ATG.lean](ATG.lean) is the library entry point. The [formalization guide](FORMALIZATION.md) describes the scope of the checks and the correspondence between manuscripts and Lean declarations.
