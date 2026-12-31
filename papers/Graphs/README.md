# Equality and sharp information bounds for bipartite graph tensor prices

[Read the paper](graph-prices.pdf) · [TeX](graph-prices.tex) · [Formalization guide](../../FORMALIZATION.md) · [ATG papers](../../README.md)

Take a bipartite graph and label each edge by its own basis vector. Place the two endpoints and the label at the vertices of a unit equilateral triangle. Can the entropies of those three observations account for the entire tensor price?

**One missing corner of a rectangle forces a strict gap** for every compatible complex spectral system on the plane and every ordered unit equilateral triangle. Such systems exist. Choose the system and triangle once, before choosing any graph or law. For this price the same three-edge pattern determines the sharp coefficient in an information bound for all finite joint laws.

**Lean 4 formalization.** Every theorem, lemma, proposition and corollary in this paper has a Lean proof under its stated hypotheses. No external theorem is assumed without proof. The [checks](../../README.md#checking-the-lean-project), including the [full graph check](../../checks/Graphs/README.md) in Lean 4.35.0, cover all transitive dependencies and report no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

## The graph test

For a nonempty finite simple bipartite graph $G$ and an edge law $P$ with endpoints $X,Z$, write

$$
T_G=\sum_{(i,j)\in E}e_i\otimes e_j\otimes e_{(i,j)},
\qquad D(P)=\frac{S(X)+S(Z)+S(X,Z)}{2}.
$$

Use natural logarithms and the price normalization $H=\tfrac32\ln f$. Then $H(T_G)\ge\max_P D(P)$. Equality holds precisely when every component containing an edge is complete bipartite. Otherwise, for $M$ edges,

$$
H(T_G)-\max_P D(P)>\frac{1}{12500M^{7/3}}.
$$

## Before taking the maximum

Fix the empirical frequencies of the edges in a long word. Write $\Delta(P)$ for the excess of the resulting asymptotic price per letter over $D(P)$, and $C$ for the component of the positive support containing the sampled edge. The excess vanishes exactly when $X$ and $Z$ are conditionally independent given $C$. Its sharp bound is

$$
\Delta(P)\le\alpha_H\bigl(I(X;Z)-S(C)\bigr),
\qquad \frac1{4300}<\alpha_H\le\frac12.
$$

To find the optimal coefficient it suffices to study a path with masses $u,1-2u,u$ in order. The ratio of excess to mutual information tends to $\alpha_H$ as $u$ tends to zero.

This coefficient reappears in graphs with a small fraction $\rho$ of missing pairs. If the mean squared missing fractions in the rows and in the columns are both $o(\rho)$, then on an $m$ by $n$ grid

$$
\ln(mn)-H(T_G)=(1/2-\alpha_H)\rho+o(\rho)
$$

with no restriction on the aspect ratio. Conversely, if $\rho$ tends to zero and $\alpha_H<1/2$, this first-order formula forces the same dispersion condition. Whether $\alpha_H$ can reach $1/2$ or depend on the price remains open.

## Lean 4 proofs

The [placement proof](../../checks/Graphs/ATG/Graphs/Plane/Existence.lean) applies the [spectral plane theorem used in paper A](../../checks/A/ATG/A/Planar/Existence.lean). It identifies the original price at any ordered unit equilateral triangle with the evaluation used in the graph arguments. The [simultaneous theorem](../../checks/Graphs/ATG/Graphs/Realized/Results.lean) supplies one system and triangle for the graph classification, individual laws, numerical bounds and asymptotics together.

The [abstract proof](../../ATG/Graphs/Rules.lean) needs the local rules in three orders and one estimate on the standard and Walsh bases at dimension $2^{64}$. [Paper A v1.1.1](https://hexagonmath.org/abs/2612.10399v2) proves that estimate by a rectangle calculation. The [change of order](../../ATG/Graphs/Plane/Rules.lean) uses the two relevant wire lengths. It requires no symmetry of the price and no general Gaussian cut formula. The earlier hypotheses still imply these rules.

See the proofs of the [equality cases](../../ATG/Graphs/Classification.lean), [three-edge limit](../../ATG/Graphs/Alpha.lean), [sharp bound](../../ATG/Graphs/Sharp.lean) and [first-order asymptotics](../../ATG/Graphs/Near.lean).
