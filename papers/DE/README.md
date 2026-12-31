# A four-digit threshold for two-term transformations and exact scheduling on projective lines

[Read the paper](a-four-digit-threshold-for-two-term-transformations-and-exact-scheduling-on-projective-lines.pdf) · [TeX](a-four-digit-threshold-for-two-term-transformations-and-exact-scheduling-on-projective-lines.tex) · [Formalization guide](../../FORMALIZATION.md) · [ATG papers](../../README.md)

How many digits of one four-point configuration can two linear images transform into another? The answer changes at four digits. The construction there poses a second question. If the total supply of each word covers the total demand, can the moves be executed in some order?

**Lean 4 formalization.** Every theorem, lemma, proposition and corollary in this paper has a Lean proof under its stated hypotheses. No external theorem is assumed without proof. The [checks](../../README.md#checking-the-lean-project) cover all transitive dependencies and report no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

## D · Where two images cease to suffice

Take two projectively inequivalent four-point configurations on a line over any field. Each word of length $n$ gives a tensor product of $n$ directions. Record the word on two label legs, with a distinct label for each copy. Start with $q$ copies of each source word and ask for $p$ of each target word as a sum of two images. Each image can mix whole words and copies within either label leg, while acting separately on the digits.

- At lengths one through three, one copy suffices.
- At four digits, $p=q=d$ works for **every** $d\ge2$. Equivalently, one copy suffices with a borrowed and returned shared index of dimension $d$ on the label legs. The case of one copy without a catalyst remains open.
- At five or more digits, $64p\le63q$. This holds even with a nonzero finite returned catalyst when its third leg is acted on separately from the digits.

The [rank test](../../ATG/D/RankTest.lean) and [catalyst bound](../../ATG/D/Catalyst.lean) in Lean explain the loss. The [four-digit construction](../../ATG/E/Threshold.lean) goes in the other direction.

## E · When a balance can be scheduled

On a coordinate line only one digit varies. An elementary move replaces an inventory on the line by another with one fewer occurrence. Let $s$ be the initial inventory and $t$ the desired one. For a finite family of lines, a schedule exists exactly when some multiset of permitted moves, with inputs $u_j$ and outputs $v_j$, satisfies the componentwise inequality

$$
t+\sum_j u_j\le s+\sum_j v_j.
$$

A proposed multiset may have circular dependencies. The proof breaks a cycle by removing one input and one output from each move on it. This changes the moves while preserving the balance.

On the four-digit grid of six directions used in the construction, the maximum output per input copy depends on the number of parallel stages.

| Stages | 2 | 3 | 4 | 5 or more |
| --- | --- | --- | --- | --- |
| Best line rate $p/q$ | $35/36$ | $1445/1443$ | $2091/2077$ | $721/715$ |

Three stages first allow equal positive multiplicities. Five attain the best line rate, for instance with $q=34320$ and $p=34608$. This also explains a limitation of the rank method. For the two chosen alignment maps, every common linear matrix test still passes after the one-copy target side is scaled by $721/715$.

## Lean 4 proofs

Lean verifies that [simultaneous line moves](../../ATG/E/LineFamily.lean) satisfy the parallel rules used in the [scheduling proof](../../ATG/E/Scheduling.lean). The [application to lines](../../ATG/E/Stationary.lean) gives the sufficiency direction of the [balance criterion](../../ATG/E/StaticBalance.lean). For the [depth bounds](../../ATG/E/Depth.lean), the proof of the [sharp rates](../../ATG/E/LineRates.lean) combines explicit schedules with matching upper bounds. The [Python checker](../../checks/DE/verify.py) independently verifies the [finite certificates](../../checks/DE/certificates.json).
