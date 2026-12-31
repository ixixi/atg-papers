# ATG papers

How much of a configuration survives when its points become the columns of a tensor? A single exact value can recover a whole list of block sizes. A transformation can become possible when an auxiliary dimension doubles, then fail when it increases by one. These five papers study what linear maps, limits and local observations can detect.

**Lean 4 formalization.** Every theorem, lemma, proposition and corollary in these five papers has a Lean proof under its stated hypotheses. No external theorem is assumed without proof. The [checks](#checking-the-lean-project) cover all transitive dependencies and report no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

The [formalization guide](FORMALIZATION.md) links the statements and their hypotheses to the proofs. The [graph proofs](checks/Graphs/README.md) establish the existence of a spectral system on the plane and apply the estimates to every compatible system and ordered unit equilateral triangle.

## Paper A v1.1.1 and the first three preprints

Tag [v1.0.1](https://github.com/ixixi/atg-papers/tree/v1.0.1) fixes the earlier versions of A, B and DE, their Lean proofs and finite certificates. [Paper A v1.1.1](https://hexagonmath.org/abs/2612.10399v2) revises [Hexagon 2612.10399v1](https://hexagonmath.org/abs/2612.10399v1).

**[A · Recovering principal blocks from tensor minima](papers/A/README.md)** · [PDF](papers/A/tensor-minima-sharp-recovery-of-principal-blocks-and-planar-price-gaps.pdf) · [TeX](papers/A/tensor-minima-sharp-recovery-of-principal-blocks-and-planar-price-gaps.tex)

At weight $2/3$, one minimum distinguishes all positive principal block data up to seven columns. Why is eight the first collision, and which single sample works for lists of every size? Version 1.1.1 constructs the singleton quantum functional, proves the rectangle price by a weighted swap and separates planar prices. For each integer $a\ge39$, the same rational matrices $A,V$ work at every $A+\lambda V$ with $\lambda\ne0$ and for every nonempty family of spectral systems paired with ordered unit equilateral triangles. The comparison allows the system and triangle to change after perturbation.

**[B · Induced paths, clique covers and cycle filtering](papers/B/README.md)** · [PDF](papers/B/dense-induced-paths-in-the-boolean-lattice-the-second-term-for-clique-covers-and-optimal-cycle-filtering.pdf) · [TeX](papers/B/dense-induced-paths-in-the-boolean-lattice-the-second-term-for-clique-covers-and-optimal-cycle-filtering.tex)

Nine independent samples from a three-edge path suffice to select a uniform cycle of 128 edges. A construction on adjacent levels of the Boolean lattice also gives the second term in the clique cover number of a path complement.

**[D and E · Two-term transformations and exact scheduling](papers/DE/README.md)** · [PDF](papers/DE/a-four-digit-threshold-for-two-term-transformations-and-exact-scheduling-on-projective-lines.pdf) · [TeX](papers/DE/a-four-digit-threshold-for-two-term-transformations-and-exact-scheduling-on-projective-lines.tex)

For two inequivalent four-point configurations on a projective line, two images suffice at four digits with any shared label dimension at least two. At five digits even a returned catalyst cannot prevent a loss under the stated separation of maps.

## Additional preprints

These two papers and their proofs are included on this branch after v1.0.1.

**[Graph prices · When is the entropy bound exact?](papers/Graphs/README.md)** · [PDF](papers/Graphs/graph-prices.pdf) · [TeX](papers/Graphs/graph-prices.tex)

One missing corner of a rectangle forces a positive gap for every compatible system and ordered unit equilateral triangle. A single system and triangle work for all graphs and laws. For each such price, a limit on three edges determines the sharp information bound for every finite joint law.

**[Projective configurations · When does a catalyst cancel?](papers/Cancellation/README.md)** · [PDF](papers/Cancellation/projective-cancellation.pdf) · [TeX](papers/Cancellation/projective-cancellation.tex)

For every $m\ge 2$ there is a fixed pair of complex configurations for which degeneration with a GHZ catalyst of dimension $q$ is possible exactly when $m$ divides $q$.

The [manuscripts](papers/README.md) share one Lean library. AI systems contributed mathematical arguments, drafting, Lean formalization and checks.

## Checking the Lean project

Paper A has [additional checks](checks/A/README.md) that use the same sources under Lean 4.35.0, together with the Euclidean spectral placement library. The [final audit](checks/A/Final.lean) includes the existence of a planar system and the separation theorem for the full family. The [full graph check](checks/Graphs/README.md) uses this same environment and proves all four families of graph estimates for one system and triangle chosen before the graphs, laws and sequences. The following commands check the common library.

The [toolchain](lean-toolchain) selects Lean 4.37.1. The [Lake manifest](lake-manifest.json) pins Mathlib and the other dependencies. From the repository root of the revision you wish to check, with Lean and Lake available, run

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

## Selected statements for Palomar

The comparison modules retain the selected statements from v1.0.1. Each row has its own [Comparator](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md) configuration and metadata. The [formalization guide](FORMALIZATION.md) covers the broader library.

| Paper | Compared results | Files |
| --- | --- | --- |
| A | Tensor lower bound, attainment under the explicit quantum functional hypotheses, and sharp recovery of positive principal blocks. The comparison statement for attainment retains its original hypotheses. Paper A v1.1.1 proves those hypotheses in the main library. | [Challenge](ATGReview/A/Challenge.lean) · [Solution](ATGReview/A/Solution.lean) · [Configuration](ATGReview/A/comparator.json) · [Metadata](ATGReview/A/formalization.yaml) |
| B | Dense induced paths and cycles, the shift in the disjointness graph and the second term in edge clique covers of path and cycle complements. The selection ends before the filtering results. | [Challenge](ATGReview/B/Challenge.lean) · [Solution](ATGReview/B/Solution.lean) · [Configuration](ATGReview/B/comparator.json) · [Metadata](ATGReview/B/formalization.yaml) |
| DE | The four-digit construction, the shared-index equivalence and bounds on multiplicities with and without a returned catalyst. The four-digit case with one copy and no catalyst remains open. | [Challenge](ATGReview/DE/Challenge.lean) · [Solution](ATGReview/DE/Solution.lean) · [Configuration](ATGReview/DE/comparator.json) · [Metadata](ATGReview/DE/formalization.yaml) |

Each Challenge imports only Mathlib and states the selected theorems with deliberate proof placeholders. Each Solution imports the underlying proofs independently and supplies the proofs of those statements under the same axiom restrictions. The default `ATG` target and its audit import neither comparison module.

On a revision containing these files, run `lake build ATGReview` to compile all three pairs. The [manual preflight workflow](.github/workflows/palomar-preflight.yml) runs Palomar's full mechanical preflight separately for each pair at the selected commit. Editorial review and registration are separate steps.

Yuri Odagiri directed the research and maintains the project. AI systems generated most of the work. Separate AI agents reviewed the preprints and their correspondence with the Lean library. Yuri Odagiri checked and understood parts of the work. Only AI agents reviewed the Lean code.

## Licenses

The code is available under the [Apache License 2.0](LICENSE). All five preprints and their TeX sources are available under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).
