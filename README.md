# Equality and sharp information bounds for bipartite graph tensor prices

[Paper](papers/Graphs/graph-prices.pdf) · [TeX](papers/Graphs/graph-prices.tex) · [Hexagon](https://hexagonmath.org/abs/2612.11454v2) · [Proof guide](FORMALIZATION.md)

Which bipartite graph tensors have their entire price accounted for by entropy? For a nonempty finite simple graph, equality holds precisely when each component containing an edge is complete bipartite. A missing corner in one rectangle forces a strict gap. A path of three edges also determines the optimal coefficient in a bound for individual laws.

**One spectral price works throughout.** The [existence proof](ATG/A/Planar/Existence.lean) applies the spectral plane theorem over the complex numbers. The [placement argument](ATG/Graphs/Plane/Existence.lean) restricts such a system to an ordered unit equilateral triangle. For every compatible system and every such triangle, [the four sets of results](ATG/Graphs/Realized/Results.lean) hold together. The price and triangle can be fixed before the graphs, finite laws and sequences.

This project extracts the full graph development from the [ATG library](https://github.com/ixixi/atg-papers/tree/f60347423bb98d2a23165f07a0997c9caa6f720b). The paper and TeX are unchanged from [R08](https://github.com/ixixi/atg-papers/tree/f71fec1ec1938dc4152d5a21d6de72246ada3987). Every theorem, lemma, proposition and corollary in the paper has a Lean proof under its stated hypotheses.

## Comparator selection

The [Challenge](ATGReview/Graphs/Challenge.lean) states nine results using only Mathlib. The [Solution](ATGReview/Graphs/Solution.lean) applies the corresponding proved theorems. See the [configuration](ATGReview/Graphs/comparator.json) and [metadata](ATGReview/Graphs/formalization.yaml). Each name below is in the namespace `ATGReview.Graphs`.

| Name | What is compared |
| --- | --- |
| `realization` | Sections 1 and 2. One evaluation satisfies the local and product rules at three orderings and inequality (W) for the standard and Walsh bases at dimension $2^{64}$. |
| `classification` | Theorem 1.1. A maximizing law can be chosen before the evaluation. The equality criterion and the strict gap in the remaining case are uniform over the evaluations. |
| `path_gap` | Theorem 1.1 and Corollary 16.3. An induced three-edge path gives both a degree-sensitive bound and a gap greater than $1/(12500 M^{7/3})$ for $M$ edges. |
| `law_equality` | Theorem 14.2. The excess vanishes exactly at conditional independence given the support component. This is equivalent to the mutual information being the component entropy. |
| `residual_bound` | Theorem 14.2. Excess and residual information decompose over components. The former is at most $\alpha$ times the latter. |
| `binary_sharp` | Theorem 14.2. Positive laws on a three-edge path already require this coefficient. |
| `sharp` | Theorems 12.1 and 13.2 and Corollary 16.1. A balanced path limit gives the least upper bound for all laws of positive mutual information, with $1/4300 < \alpha \le 1/2$. |
| `first_order` | Theorem 18.1. For positive missing fraction $\rho$ and row and column mean squared defects of order $o(\rho)$, the loss divided by $\rho$ tends to $1/2-\alpha$. |
| `first_order_iff` | Theorem 18.1. The converse assumes $\rho$ tends to zero and $\alpha<1/2$. Strict positivity of this loss coefficient remains open. |

The existence comparison asks for the [rules](ATG/Graphs/Rules.lean) used by the graph proofs. The proof obtains them from the full plane construction. With the edge last the evaluation is `f`. The graph inequalities use `middle f` and the price is $3/2$ times the natural logarithm of the evaluation. The full condition `System f` entails `Both (middle f)`. Statements taking only `Both` apply directly to that ordering. No reflection symmetry of the price is required. For the component formulas use the positive cells as outcomes, so zero cells of the joint law are allowed.

The full plane and placement statements, the explicit optimizer, the auxiliary variable estimates, the cycle constructions and the finite sampling estimates are included in the library outside this comparison. The [paper overview](papers/Graphs/README.md) gives the main formulas.

## Checking the Lean project

Use [Lean 4.35.0](lean-toolchain) and the [pinned dependencies](lake-manifest.json). From the project root run

~~~sh
lake exe cache get
lake build ATG
lake build ATGReview.Graphs.Challenge ATGReview.Graphs.Solution
~~~

The default [library](ATG.lean) includes the spectral plane proof and imports neither comparison file. Only the nine proofs in the Challenge have placeholders. The [audit](checks/Graphs/README.md) covers types, proof terms and transitive axiom dependencies. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

The original preprint refers to a separate audit script in [the R08 project](https://github.com/ixixi/atg-papers/tree/f71fec1ec1938dc4152d5a21d6de72246ada3987/checks/Graphs). Here the placement proofs are in the same Lake project as the graph arguments. [Third-party sources](vendor/README.md) include the explicit dependencies of the spectral plane proof.

YURI ODAGIRI directed the research and maintains the formalization. AI systems generated most of the manuscript and code. Codex agents developed the proofs, manuscript and comparison. A ChatGPT review suggested stronger information bounds for an earlier revision. Separate agents reviewed the paper and its correspondence with the Lean development before the comparison was prepared. YURI ODAGIRI checked and understood parts of the work. Only AI agents reviewed the Lean code. Priority of formalization is unknown.

The original code is under [Apache 2.0](LICENSE). The paper and its TeX source are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The third-party licenses and attributions in [vendor](vendor/README.md) apply to those files.
