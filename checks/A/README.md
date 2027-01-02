# Checking Paper A v1.1.1

The [library](../../ATG.lean) contains the minimum, recovery and separation proofs in a single Lean 4.35.0 project. The [Lake manifest](../../lake-manifest.json) pins Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The [vendor directory](../../vendor/README.md) supplies the additional dependencies for the spectral plane theorem.

From the repository root, run

~~~sh
(cd vendor && sha256sum -c SHA256SUMS)
lake exe cache get
lake build ATG
lake lean checks/A/Core.lean
lake lean checks/A/Placements.lean
lake lean checks/A/Final.lean
~~~

The three files use `#check`, `#print` and `#print axioms` to report types, proof terms and transitive axiom dependencies. Check the reports against the [formalization guide](../../FORMALIZATION.md). The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

| File | Declarations | What to look for |
| --- | ---: | --- |
| [Core](Core.lean) | 854 | The singleton quantum functional, the matroid minimum, recovery, the perturbation argument and the Walsh calculation. |
| [Placements](Placements.lean) | 164 | The [three-site calculation](../../TrianglePrices), normalization, the passage from a compatible system to triangle evaluations and the gap for every nonempty family of placements. |
| [Final](Final.lean) | 7 | OpenAI’s [spectral plane theorem](../../vendor/oai/OAI/LinearAlgebra/SpectralBooks/EveryField.lean) and six [consequences](../../ATG/A/Planar/Existence.lean), including existence over the complex numbers, uniform separation and rational realizations. |

A [compatible system](../../ATG/A/Planar/Compatible.lean) prices a binary wire by its length. Each finite set of at least two distinct sites has a common scaled spectral point, compatible with grouping and the insertion of trivial legs. The [uniform theorem](../../ATG/A/Planar/Uniform.lean) fixes the rational matrices before the parameter, family, seminorm and tolerance. The [individual bounds](../../ATG/A/Planar/Individual.lean) allow independent systems and ordered unit equilateral triangles at the two ends.

The [original verification instructions](https://github.com/ixixi/atg-papers/tree/7cb26d851bb8e768c9686876e9272e948de99a4d/checks/A) describe the separate build used for the published preprint. Here Lake builds the placement proofs and their dependencies together with the rest of the library. The three audit files above are independent of the [Comparator modules](../../README.md#comparator-selection).
