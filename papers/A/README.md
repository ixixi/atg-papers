# Tensor minima, sharp recovery of principal blocks and planar price gaps

[Read the paper](tensor-minima-sharp-recovery-of-principal-blocks-and-planar-price-gaps.pdf) · [TeX](tensor-minima-sharp-recovery-of-principal-blocks-and-planar-price-gaps.tex) · [Formalization guide](../../FORMALIZATION.md) · [ATG papers](../../README.md)

Four independent columns and eight parallel nonzero columns both give the tensor minimum $4$ at label weight $2/3$. Is there a smaller collision? **With at most seven columns, this one number determines every positive principal block size and rank increment.**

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

The lower bound applies to every evaluation in the class. Using the spectral results of Christandl, Vrana and Zuiddam, the paper shows that a singleton quantum functional attains the bound for every split of the label weight. For the opening pair the formula gives $4$ and $8(1/8)^{1/3}=4$.

## The arithmetic of a sample

Any $2k$ distinct exact samples in $(0,1)$ determine up to $k$ positive blocks. Fewer fixed rational positions always admit collisions when the list size is unrestricted. At a single reduced rational position $s=h/q$, the smallest size bound admitting a collision is exactly

$$
\min\left\lbrace 2^q,\,3^h\left\lceil\frac{3^{q-h}}{2^h}\right\rceil\right\rbrace.
$$

The paper also constructs **one explicit irrational position** that works for all finite lists. These recovery statements use the numerical formula alone. They concern exact values and recover the pairs $(m_h,r_h)$, leaving label names and the number of zero columns undetermined.

## What can change under a perturbation?

The final part constructs arbitrarily close rational matrices of size $2^{64a}\times 2^{65a}$ realizing the same uniform oriented matroid. For integers $a\ge39$, the infimum planar price after perturbation exceeds the supremum local price before it by more than $0.15a-5.8$ and at most $a/2$ bits. This comparison uses the existence theorem and Gaussian cut formula of *Arithmetic tensor geometry* as external inputs.

The Lean proofs separate the [minimum](../../ATG/A/Minimum.lean), [sample count](../../ATG/A/SharpRecovery.lean), [size bound](../../ATG/A/SizeRule.lean) and [first collisions](../../ATG/A/SizeCollision.lean). See also the [universal sample](../../ATG/A/UniversalProbe.lean) and [planar comparison](../../ATG/A/PriceGap.lean).
