# Dense induced paths in the Boolean lattice, the second term for clique covers and optimal cycle filtering

[Read the paper](dense-induced-paths-in-the-boolean-lattice-the-second-term-for-clique-covers-and-optimal-cycle-filtering.pdf) · [TeX](dense-induced-paths-in-the-boolean-lattice-the-second-term-for-clique-covers-and-optimal-cycle-filtering.tex) · [Formalization guide](../../FORMALIZATION.md) · [ATG papers](../../README.md)

Two observers sample a pair of bits supported on $10,00,01$ with positive probabilities $x,z,y$. Each sees just one side of the resulting words. They may accept or reject using independent private randomness. How many independent samples do they need so that, conditional on both accepting, the original word pairs are uniform on the edges of a 128-edge cycle?

**Nine samples are necessary and sufficient.** A deterministic choice of words succeeds with probability $128x^4y^4z$. If $x=y\ge z$, even an unlimited sample budget cannot improve that probability.

**Lean 4 formalization.** Every theorem, lemma, proposition and corollary in this paper has a Lean proof under its stated hypotheses. No external theorem is assumed without proof. The [checks](../../README.md#checking-the-lean-project) cover all transitive dependencies and report no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

## Where the Boolean lattice enters

Write $S$ for the positions of the ones on the left and $T$ for the positions of the zeroes on the right. The pair is possible exactly when $S\subseteq T$. Thus a single unintended containment gives an extra edge that spoils the cycle.

The construction chooses $k$-sets $S_i$ in cyclic order and $(k+1)$-sets $T_j=S_j\cup S_{j+1}$ with

$$
S_i\subseteq T_j\quad\Longleftrightarrow\quad i=j\ \text{or}\ i=j+1
$$

with indices taken modulo the number of lower sets. Fix $0<\delta<1/2$. For sufficiently large $d$ and $\delta d\le k\le(1-\delta)d$, every count from three up to $c_\delta\binom{d}{k}$ lower sets occurs for some constant $c_\delta>0$.

## Two asymptotic consequences

How many cliques cover the edges of the complement of an $N$-vertex path or cycle? The induced paths and cycles give a matching upper bound for the second term. In both cases the answer is

$$
\log_2 N+\tfrac12\log_2\log_2 N+O(1).
$$

For the observers, let $x^\rho+y^\rho=1$. The optimal success probability for a uniform $2n$-cycle has order

$$
\Theta\left(n^{1-1/\rho}(\log n)^{-1/(2\rho)}\right).
$$

The bounded factor still carries information. For three equiprobable edges the upper limit of the normalized optimum is at least three times the positive lower limit.

## Lean 4 proofs

The proofs use Mathlib for Sperner’s theorem, Stirling’s bounds and the M. Riesz extension theorem. The library’s separate [comparisons over primes](../../ATG/B/PrimeSelection.lean) have additional hypotheses that the paper does not use.

Start with the [nine-sample example](../../ATG/B/Nine.lean), or follow the [dense construction](../../ATG/B/Dense.lean) to the [clique cover bound](../../ATG/B/SecondTerm.lean), [filtering problem](../../ATG/B/Filters.lean) and [oscillations](../../ATG/B/Oscillation.lean).
