# Checking graph prices

[Return to the paper](../../papers/Graphs/README.md) · [Formalization guide](../../FORMALIZATION.md#graphs-equality-and-sharp-information-bounds-for-bipartite-graph-tensor-prices)

The full check uses Lean 4.35.0 for every proof from the existence of a complex spectral system on the plane through the graph theorems. The common library also checks the arguments for an evaluation satisfying the local rules and the Walsh bound with Lean 4.37.1.

## Running the full check

Use Python 3.10 or later, Git and elan. From the repository root follow [the dependency setup for paper A](../A/README.md#dependencies) through the checkout of the three source trees and their cache checker. This sets `work` and `LEAN_PATH`, installs Lean 4.35.0, and pins Mathlib to `56a005855ea17e0b0958f73ec801ae140b0a1679` and the [vendor sources](https://github.com/ixixi/specht-rank-separation/tree/35ad9d984c700fa539bf3f60f6d5ada29ca84a7a/vendor) to `35ad9d984c700fa539bf3f60f6d5ada29ca84a7a`. Run

~~~sh
python3 checks/Graphs/verify.py --vendor "$work/deps/vendor" --output "$work/graphs"
~~~

For a trusted local cache from the dependency project, [set the cache path and its independently saved SHA-256 digest](../A/README.md#reuse-a-checked-local-build) and run

~~~sh
python3 checks/Graphs/verify.py --vendor "$work/deps/vendor" \
  --built "$cache" --cache-sha256 "$cache_sha256" --output "$work/graphs"
~~~

Choose one mode per output directory. An existing checked build of paper A in the same mode can serve as the output directory. The [checker](verify.py) runs the [three audits of A](../A/verify.py), then checks the graph proofs in the same environment. It reuses matching local objects and verifies the sources and objects in the external cache before using them. Changed imports trigger recompilation of their dependents. For an independent source build use the first command and a fresh directory. Neither mode writes to the main Lake build.

The output includes `sources.sha256` for A, `graphs.sha256` for the combined sources and `logs/` for the compiler and proof reports. The checks inspect types, print proof terms and reject missing axiom reports, inaccessible bodies and transitive axioms outside `propext`, `Classical.choice` and `Quot.sound`.

## Following the proof

1. [Laws.lean](Laws.lean) covers the shared entropy and cycle results and the [common graph proofs](../../ATG/Graphs). The [rules](../../ATG/Graphs/Rules.lean) use one evaluation in three orders, with one estimate on the standard and Walsh bases at dimension $2^{64}$. The [wire calculation](../../ATG/Graphs/Plane/Rules.lean) proves the two required changes of order for a network. The rectangle argument in A supplies the estimate.
2. [Placed.lean](Placed.lean) checks the [realization](ATG/Graphs/Plane/Existence.lean) for every compatible system and ordered unit equilateral triangle. It uses [plane_exists](../A/ATG/A/Planar/Existence.lean), which applies OpenAI’s [spectral plane theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/LinearAlgebra/SpectralBooks/EveryField.lean) over the complex numbers.
3. The [four conclusions](ATG/Graphs/Realized/Bounds.lean) quantify over graphs, laws, finite lists and graph sequences. In [Results.lean](ATG/Graphs/Realized/Results.lean), `placed_results` proves these conclusions on every placement and `simultaneous_results` obtains a single system and triangle for all four. The converse about missing pairs retains the hypotheses of vanishing missing density and a strictly positive loss coefficient.
