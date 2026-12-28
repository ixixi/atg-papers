# Formalization guide

## Current scope

There are no ATG theorem declarations yet. The [audit file](checks/Verify.lean) imports the [library root](ATG.lean) and checks the existing Mathlib theorem `Finset.card_le_card`. This tests the build, the printed type and proof, and the report of axiom dependencies.

## Locating a proof

For each result, record the manuscript ID, TeX label and location, the precise hypotheses and conclusion, and a link to the Lean file with the fully qualified declaration name. Include unnumbered consequences and assertions in figures or tables. Give each use of a shared result its own manuscript reference. Separate definitions, results from dependencies, and new proofs.

For each declaration, check the type, proof term and axioms using `#check`, `#print` and `#print axioms`. Import the defining module with `import all` when the proof body would otherwise be hidden. The standard foundational axioms allowed here are `propext`, `Classical.choice` and `Quot.sound`.

Compare the mathematical statement with the Lean type in both directions, including the field, quantifier order, constants, units and limiting regime. A successful build alone cannot establish that correspondence.
