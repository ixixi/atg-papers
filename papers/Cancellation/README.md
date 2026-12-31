# Catalyst cancellation and GHZ divisibility for projective configurations

[Read the paper](projective-cancellation.pdf) · [TeX](projective-cancellation.tex) · [Formalization guide](../../FORMALIZATION.md) · [ATG papers](../../README.md)

A two-dimensional GHZ catalyst enables a degeneration of one configuration of 30 points into another. A three-dimensional one fails. A four-dimensional one succeeds again. **The same pair works in every even dimension and fails in every odd dimension.**

**Lean 4 formalization.** Every theorem, lemma, proposition and corollary in this paper has a Lean proof under its stated hypotheses. No external theorem is assumed without proof. The [checks](../../README.md#checking-the-lean-project) cover all transitive dependencies and report no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

## Why parity enters

Record a list $X$ of nonzero vectors by $L_X=\sum_i e_i\otimes e_i\otimes x_i$, and let $G_q=\sum_{j=1}^q e_j\otimes e_j\otimes e_j$. In a degeneration we take a limit of single local images. Within each of the three grouped legs the maps may mix the record and catalyst coordinates arbitrarily. The limit must return the catalyst.

In the 30-point example, the target has minimal dependent sets of lengths $3,4,5,5,6,7$ in each copy. The proof reduces the degeneration to a matching problem. The source can supply the length four only in pairs, by a split $4+4$. With $q$ copies there are exactly $q$ demands of length four. This explains the obstruction for odd $q$, and an explicit construction realizes every even $q$.

## Every divisor occurs

For each integer $m\ge2$ the paper constructs a fixed pair $X,Y$ of simple spanning configurations of $8m^2-2$ points represented in $\mathbb C^{8m^2-4m}$. For every $q\ge1$,

$$
L_X\otimes G_q\ \text{degenerates to}\ L_Y\otimes G_q
\quad\Longleftrightarrow\quad m\mid q.
$$

How far can a degeneration move the underlying columns? Over the complex numbers a proper degeneration between simple records of equal column rank must increase the number of connected components of the column matroid.

For invertible local maps the cancellation law is unconditional. Over any field, if the two records become isomorphic after tensoring with the same nonzero catalyst, they were already isomorphic. This includes repeated points and lists that do not span. Central projections and linear incidence tests recover the multiplicities.

## Lean 4 proofs

For the orbit argument, Lean [constructs the action and computes its derivative](../../ATG/Cancellation/DegAction.lean). See the proofs of [component growth](../../ATG/Cancellation/DegStrict.lean), [cancellation for isomorphisms](../../ATG/Cancellation/Isomorphism.lean) and [divisibility](../../ATG/Cancellation/GhzDivisor.lean). The [30-point example](../../ATG/Cancellation/GhzThirty.lean) specializes divisibility to parity and checks the displayed block sizes.
