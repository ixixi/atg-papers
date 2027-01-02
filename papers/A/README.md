# Tensor minima, sharp recovery of principal blocks and planar price gaps

[Read the paper](tensor-minima-sharp-recovery-of-principal-blocks-and-planar-price-gaps.pdf) · [TeX](tensor-minima-sharp-recovery-of-principal-blocks-and-planar-price-gaps.tex) · [Formalization guide](../../FORMALIZATION.md) · [Lean project](../../README.md)

Four independent columns and eight parallel nonzero columns both give the tensor minimum $4$ at label weight $2/3$. Is there a smaller collision? **With at most seven columns, this one number determines every positive principal block size and rank increment.**

**Lean 4 formalization.** Every theorem, lemma, proposition and corollary in version 1.1.1 of this paper has a Lean proof under its stated hypotheses. No external theorem is assumed without proof. The [checks for Paper A](../../checks/A/README.md) in Lean 4.35.0 cover all transitive dependencies and report no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

## What the minimum measures

For a complex matrix $Z$ with columns $z_j$, form the tensor

$$
T_Z=\sum_j e_j\otimes e_j\otimes z_j.
$$

Consider multiplicative evaluations that are additive under direct sum, monotone under local linear maps and give a label shared by the first two factors the value $q^\alpha$ for $q$ choices, with $0<\alpha<1$. How low can such an evaluation go on $T_Z$?

Discard the zero columns. Take the largest set maximizing size divided by rank, quotient by its span and repeat. Write $m_h$ for each block size and $r_h$ for its rank increment. At $s=1-\alpha$ the minimum is

$$
G_Z(s)=\sum_h m_h\left(\frac{r_h}{m_h}\right)^s.
$$

The lower bound applies to every evaluation in the class. The singleton quantum functional of Christandl, Vrana and Zuiddam attains the bound for every split of the label weight. Appendix A gives a finite-dimensional proof of the spectral and entropy properties used for attainment. For the opening pair the formula gives $4$ and $8(1/8)^{1/3}=4$.

## The arithmetic of a sample

Any $2k$ distinct exact samples in $(0,1)$ determine up to $k$ positive blocks. Fewer fixed rational positions always admit collisions when the list size is unrestricted. At a single reduced rational position $s=h/q$, the smallest size bound admitting a collision is exactly

$$
\min\left\lbrace 2^q, 3^h\left\lceil\frac{3^{q-h}}{2^h}\right\rceil\right\rbrace.
$$

The paper also constructs **one explicit irrational position** that works for all finite lists. These recovery statements use the numerical formula alone. They concern exact values and recover the pairs $(m_h,r_h)$, leaving label names and the number of zero columns undetermined.

## What can change under a perturbation?

The final part constructs arbitrarily close rational matrices of size $2^{64a}\times 2^{65a}$ realizing the same uniform oriented matroid. For integers $a\ge39$, the infimum planar price after perturbation exceeds the supremum local price before it by more than $0.15a-5.8$ and at most $a/2$ bits. For each $a$ choose the rational starting matrix $A$ and direction $V$ once. The bounds hold for $A+\lambda V$ at **every nonzero complex parameter** and for **every nonempty family of pairs** consisting of a compatible spectral system and an ordered unit equilateral triangle. The family may depend on the parameter. Even for two planar prices chosen independently, the same bounds hold for the price after perturbation minus the price before it. No rotation or reflection invariance of a system is assumed. For every seminorm and positive tolerance, all sufficiently small positive rational parameters give the same signs of maximal minors and the same equal-weight quantum price as at $A$. The supremum before perturbation uses all local evaluations, including those without a planar extension.

A local Walsh transformation and two long intersecting segments give the price on the rectangle independently of the Gaussian cut formula. The [proof of nonemptiness and separation](../../ATG/A/Planar/Existence.lean) applies OpenAI’s [formalized spectral plane theorem](../../vendor/oai/OAI/LinearAlgebra/SpectralBooks/EveryField.lean) over the complex numbers.

## Lean 4 proofs

For recovery, start with the [minimum](../../ATG/A/Minimum.lean), [sample count](../../ATG/A/SharpRecovery.lean), [size bound](../../ATG/A/SizeRule.lean), [first collisions](../../ATG/A/SizeCollision.lean) and [universal sample](../../ATG/A/UniversalProbe.lean). For price gaps, see the [uniform comparison](../../ATG/A/Planar/Uniform.lean) and [independent systems](../../ATG/A/Planar/Individual.lean).

## Version

[Hexagon 2612.10399v2](https://hexagonmath.org/abs/2612.10399v2) and [Zenodo 1.1.1](https://doi.org/10.5281/zenodo.25847475) identify this version. Its [original Lean development](https://github.com/ixixi/atg-papers/tree/7cb26d851bb8e768c9686876e9272e948de99a4d) includes the [singleton construction](../../ATG/A/CVZ/Existence.lean), the [direct rectangle proof](../../ATG/A/Planar/Rays.lean) and the [cut formula for the codes used here](../../ATG/A/Planar/Calibrated.lean). This distribution combines the proofs in one Lake project and adds the [comparison statements](../../ATGReview/A/Challenge.lean).
