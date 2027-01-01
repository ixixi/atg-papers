# Catalyst cancellation and GHZ divisibility for projective configurations

[Paper](papers/Cancellation/projective-cancellation.pdf) · [TeX](papers/Cancellation/projective-cancellation.tex) · [Formalization guide](FORMALIZATION.md) · [Hexagon](https://hexagonmath.org/abs/2612.11427v1)

Can adjoining a tensor, mixing its coordinates with the original ones and returning it unchanged make a transformation possible? For reversible local maps of labelled configurations the answer is no over every field. For limits of single local images over the complex numbers, one pair of 30-point configurations works with a diagonal catalyst in every even dimension and fails in every odd one.

This is the Cancellation part of the [ATG library](https://github.com/ixixi/atg-papers/tree/f60347423bb98d2a23165f07a0997c9caa6f720b). All 89 [proof files](ATG/Cancellation/) and the preprint are unchanged from [C04](https://github.com/ixixi/atg-papers/tree/5c448b86f4656ecbb4e0800ebbd3e125cff7b97a). Every theorem, proposition, corollary and lemma in the paper has a Lean proof under its stated hypotheses.

## Comparator selection

The [Challenge](ATGReview/Cancellation/Challenge.lean) imports Mathlib and states six results with proof placeholders. The [Solution](ATGReview/Cancellation/Solution.lean) applies the proved theorems in this library. It is independent of the Challenge. See the [configuration](ATGReview/Cancellation/comparator.json) and [metadata](ATGReview/Cancellation/formalization.yaml).

| Declaration in ATGReview.Cancellation | Claim compared |
| --- | --- |
| `isomorphism` | Theorem 1.1. Over any field, two lists of nonzero columns give locally equivalent records after adjoining the same nonzero catalyst exactly when a projective transformation and a permutation identify the lists. Repetitions are allowed. The columns need not span. |
| `bare` | The same criterion holds for the records alone. |
| `strict_growth` | Theorem 1.1. For a complex degeneration at equal column rank, a simple target forces simplicity of the source. Unless the lists are projectively equivalent, the number of components of the column matroid increases strictly. |
| `central` | Theorem 8.1. For simple complex lists with spanning target, a nonzero concise catalyst with only trivial central projections preserves the existence of a degeneration in both directions of the criterion. |
| `divisibility` | Theorem 1.2. For every integer $m\ge 2$, two simple spanning lists of $8m^2-2$ points in dimension $8m^2-4m$ have no bare degeneration. The same lists admit a degeneration with a diagonal GHZ catalyst of dimension $q\ge 1$ exactly when $m$ divides $q$. An additional bilinear pairing of any positive rank preserves this test. |
| `parity` | Example 7.3. For $m=2$ the lists have 30 points in dimension 24. The theorem also gives the outcomes at dimensions 2, 3 and 4. |

Each tensor is represented as a bilinear map on the dual input legs. In the reversible case, the second input of the catalyst can even have arbitrary dimension. In the limit statements all spaces are finite dimensional. A single sequence of local images must converge against every linear test, with the catalyst returned in the limit. Singular maps are allowed. The number of components is the dimension of the space of eigenvalue lists on the given column lines, as proved in Section 4. The divisibility statements include the degenerate case $q=0$, when both tensors vanish.

The general rank inequalities, the differential formula and the application to products of lines are in the library and outside this comparison. The [guide](FORMALIZATION.md) maps manuscript labels to proofs for the whole paper. The comparison does not decide questions about sums of local images.

## Checking the Lean project

Use [Lean 4.37.1](lean-toolchain) with the [pinned dependencies](lake-manifest.json). In the project root run

~~~sh
lake exe cache get ATG.lean
lake build ATG
lake env lean -DautoImplicit=false -DwarningAsError=true checks/Verify.lean
lake build ATGReview.Cancellation.Challenge ATGReview.Cancellation.Solution
~~~

The default [library](ATG.lean) and its [audit](checks/Verify.lean) import neither comparison module. The audit checks the types, prints the terms and reports the transitive axiom dependencies of 689 declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The final build also compiles the separate comparison modules. Only the six Challenge proofs have placeholders.

YURI ODAGIRI directed the research and maintains the formalization. AI systems generated most of the manuscript and code. A ChatGPT review suggested the divisibility construction and extensions of the cancellation results. Codex agents prepared the proofs, manuscript and comparison. Separate AI agents reviewed the paper and its correspondence with the Lean development before the comparison was prepared. YURI ODAGIRI checked and understood parts of the work. Only AI agents reviewed the Lean code. Priority of formalization is unknown.

The code is under [Apache 2.0](LICENSE). The paper and its TeX source are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
