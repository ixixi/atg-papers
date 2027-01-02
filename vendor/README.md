# Sources for the spectral plane theorem

The Lean files here are identical to those in the [ATG graph submission](https://github.com/ixixi/atg-papers/tree/cdc21b98459e2120b1ed5ab3f4df4eda04560a72/vendor). That submission adapted the [Lean 4.35.0 port](https://github.com/ixixi/specht-rank-separation/tree/35ad9d984c700fa539bf3f60f6d5ada29ca84a7a/vendor) to Lean's module system. The proof of the planar price gap uses all 2,420 files through its imports.

The project uses Lean 4.35.0 and mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. Run `sha256sum -c SHA256SUMS` here to check the sources, indexes and license notices.

| Library | Files | Source and local changes | License |
| --- | ---: | --- | --- |
| OpenAI math | 2,378 | [Source](oai/PLANE-SOURCES.md) and [index](oai/PLANE-SOURCES.tsv) | [Apache 2.0](oai/LICENSE) |
| FixedPointTheorems | 5 | [Source](fixed-point-theorems/PLANE-SOURCES.md) and [index](fixed-point-theorems/PLANE-SOURCES.tsv) | [MIT](fixed-point-theorems/LICENSE) |
| Kirill Khoruzhii, *Crossing Decomposition for Subquadratic Noncommutative Circuits* | 37 | [Attribution](lemmata/PLANE-SOURCES.md) and [index](lemmata/PLANE-SOURCES.tsv) | [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) |

The [theorem for every field](oai/OAI/LinearAlgebra/SpectralBooks/EveryField.lean) is applied over the complex numbers in [the existence proof](../ATG/A/Planar/Existence.lean). The code for OpenAI math and FixedPointTheorems uses Lean modules, public imports and exposed public definitions. This allows later files to unfold those definitions. The compatibility option `backward.privateInPublic` in selected files keeps private helpers accessible by their original names. The corresponding visibility warnings are disabled locally. Files extending the elaborator have explicit meta imports. Where used in the grouped proofs, `compiler.relaxedMetaCheck` lets elaborators call local helpers from the same file. The two files [Lean435OpenPrivate](oai/OAI/Lean435OpenPrivate.lean) and [Lean435GroupedPrivate](oai/OAI/Lean435GroupedPrivate.lean) resolve private names.

The indexes record original and local source digests and describe the changes for this distribution. The paths are relative to the directory containing the respective index. Multiple original files may appear in one local compilation unit.

One module uses the Lean 4.35.0 option `backward.proofsInPublic` for proof visibility. The selection keeps the circuit batch and runtime estimates, the stack operations, the axis extension argument and the polynomial projections used for the spectral plane. It omits unrelated sections and imports the required libraries directly. The index identifies each extraction. The retained mathematical statements agree with the cited Lean 4.35.0 sources. The index also records changes to tactic scripts needed to elaborate the proofs under the module system.
