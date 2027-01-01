module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Sequences
public import ATG.Cancellation.Bare
public import ATG.Cancellation.MultiCancel
public import ATG.Cancellation.GhzThirty
public import ATG.Cancellation.GhzBoundary

/-! # Catalyst cancellation and GHZ divisibility for projective configurations

A list X labels a tensor with entries X i on the diagonal of the first two
legs. Write tensors as bilinear maps, taking covectors as inputs. A nonzero
catalyst is grouped with all three legs and must be returned unchanged.
Invertible local changes recover the projective list over any field.
For limits of single local images over the complex numbers, a fixed pair
can instead test divisibility of the GHZ dimension.
-/

@[expose] public section
noncomputable section
namespace ATGReview.Cancellation

open Module Submodule Filter
open scoped TensorProduct Topology

section

variable (𝕜 : Type) [Field 𝕜]
variable {I V : Type} [AddCommGroup V] [Module 𝕜 V]

/-- The columns are nonzero and have distinct projective directions. -/
def SimpleOver (X : I → V) : Prop :=
  (∀ i, X i ≠ 0) ∧ ∀ i j, i ≠ j → ∀ c : 𝕜, X i ≠ c • X j

/-- Unordered projective equivalence, with all rescalings explicit. -/
def ProjectiveEquivOver (X Y : I → V) : Prop :=
  ∃ (σ : Equiv.Perm I) (e : V ≃ₗ[𝕜] V), ∀ i, ∃ c : 𝕜, c ≠ 0 ∧ e (X i) = c • Y (σ i)

/-- Complex simple configurations. -/
abbrev Simple {W : Type} [AddCommGroup W] [Module ℂ W] (X : I → W) : Prop :=
  SimpleOver ℂ X

/-- Complex projective equivalence. -/
abbrev ProjectiveEquiv {W : Type} [AddCommGroup W] [Module ℂ W] (X Y : I → W) : Prop :=
  ProjectiveEquivOver ℂ X Y

end

section

variable {𝕜 : Type} [Field 𝕜]
variable {I V A B C : Type}
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup A] [Module 𝕜 A]
  [AddCommGroup B] [Module 𝕜 B] [AddCommGroup C] [Module 𝕜 C]

/-- Three independent invertible maps. The first two act on covectors. -/
def LocalEquiv (R S : A →ₗ[𝕜] B →ₗ[𝕜] C) : Prop :=
  ∃ (p : A ≃ₗ[𝕜] A) (q : B ≃ₗ[𝕜] B) (f : C ≃ₗ[𝕜] C),
    ∀ a b, f (R a b) = S (p a) (q b)

variable [Fintype I]

/-- The tensor of a labelled configuration grouped with an arbitrary catalyst. -/
def mixed (X : I → V) (R : A →ₗ[𝕜] B →ₗ[𝕜] C) :
    (I → A) →ₗ[𝕜] (I → B) →ₗ[𝕜] (V ⊗[𝕜] C) :=
  LinearMap.mk₂ 𝕜 (fun a b => ∑ i, X i ⊗ₜ[𝕜] R (a i) (b i))
    (by intros; simp [TensorProduct.tmul_add, Finset.sum_add_distrib])
    (by intros; simp [TensorProduct.tmul_smul, Finset.smul_sum])
    (by intros; simp [TensorProduct.tmul_add, Finset.sum_add_distrib])
    (by intros; simp [TensorProduct.tmul_smul, Finset.smul_sum])

variable (𝕜) in
/-- The labelled configuration tensor without a catalyst. -/
def labelledOver (X : I → V) : (I → 𝕜) →ₗ[𝕜] (I → 𝕜) →ₗ[𝕜] V :=
  LinearMap.mk₂ 𝕜 (fun a b => ∑ i, (a i * b i) • X i)
    (by intros; simp [add_mul, add_smul, Finset.sum_add_distrib])
    (by intros; simp [mul_assoc, smul_smul, Finset.smul_sum])
    (by intros; simp [mul_add, add_smul, Finset.sum_add_distrib])
    (by intros; simp [mul_left_comm, smul_smul, Finset.smul_sum])

/-- The complex labelled tensor. -/
abbrev labelled {W : Type} [AddCommGroup W] [Module ℂ W] (X : I → W) :=
  labelledOver ℂ X

end

section

variable {I V : Type} [AddCommGroup V] [Module ℂ V]

/-- The possible lists of eigenvalues on the marked lines. -/
def lineAlgebra (X : I → V) : Submodule ℂ (I → ℂ) where
  carrier := {c | ∃ f : V →ₗ[ℂ] V, ∀ i, f (X i) = c i • X i}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨f,hf⟩ ⟨g,hg⟩
    exact ⟨f+g, fun i => by simp [hf, hg, add_smul]⟩
  smul_mem' := by
    rintro c a ⟨f,hf⟩
    exact ⟨c • f, fun i => by simp [hf, smul_smul]⟩

end

section

/-- One endomorphism on each leg, with no requirement of invertibility. -/
abbrev Changes (A B C : Type) [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] := End ℂ A × End ℂ B × End ℂ C

variable {A B C : Type}
  [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C]

/-- An arbitrary one-term local image, allowing singular changes. -/
def imageBy (R : A →ₗ[ℂ] B →ₗ[ℂ] C) (g : Changes A B C) : A →ₗ[ℂ] B →ₗ[ℂ] C :=
  ((R.comp g.1).compl₂ g.2.1).compr₂ g.2.2

/-- All linear tests of the tensor must converge on the same sequence of changes. -/
def Degenerates (R S : A →ₗ[ℂ] B →ₗ[ℂ] C) : Prop :=
  ∃ g : ℕ → Changes A B C, ∀ l : Dual ℂ (A →ₗ[ℂ] B →ₗ[ℂ] C),
    Tendsto (fun n => l (imageBy R (g n))) atTop (𝓝 (l S))

end

/-- The q-dimensional diagonal tensor, acting by coordinatewise multiplication. -/
def ghz (q : ℕ) : (Fin q → ℂ) →ₗ[ℂ] (Fin q → ℂ) →ₗ[ℂ] Fin q → ℂ :=
  LinearMap.mk₂ ℂ (fun a b i => a i * b i)
    (by intros; ext; simp [add_mul]) (by intros; ext; simp [mul_assoc])
    (by intros; ext; simp [mul_add]) (by intros; ext; simp [mul_left_comm])

/-- The grouped product of a diagonal tensor with a bilinear pairing of rank r. -/
def ghzDot (q r : ℕ) :
    (Fin q × Fin r → ℂ) →ₗ[ℂ] (Fin q × Fin r → ℂ) →ₗ[ℂ] Fin q → ℂ :=
  LinearMap.mk₂ ℂ (fun a b h => ∑ k, a (h,k) * b (h,k))
    (by intros; ext; simp [add_mul,Finset.sum_add_distrib])
    (by intros; ext; simp [mul_assoc,Finset.mul_sum])
    (by intros; ext; simp [mul_add,Finset.sum_add_distrib])
    (by intros; ext; simp [mul_left_comm,Finset.mul_sum])

section

variable {𝕜 : Type} [Field 𝕜]
variable {A B C : Type} [AddCommGroup A] [Module 𝕜 A] [AddCommGroup B] [Module 𝕜 B]
  [AddCommGroup C] [Module 𝕜 C]

/-- A pair of endomorphisms that can be moved across the catalyst. -/
def AdjointPair (R : A →ₗ[𝕜] B →ₗ[𝕜] C) (p : Module.End 𝕜 A) (q : Module.End 𝕜 B) : Prop :=
  ∀ a b, R (p a) b = R a (q b)

/-- A central idempotent modulo the left radical. -/
def CentralProj (R : A →ₗ[𝕜] B →ₗ[𝕜] C) (p : Module.End 𝕜 A) : Prop :=
  (∃ q, AdjointPair R p q) ∧ (∀ a b, R (p (p a)) b = R (p a) b) ∧
    ∀ u v, AdjointPair R u v → ∀ a b, R (p (u a)) b = R (p a) (v b)

/-- The third support after applying a left endomorphism. -/
def thirdSupport (R : A →ₗ[𝕜] B →ₗ[𝕜] C) (p : Module.End 𝕜 A) : Submodule 𝕜 C :=
  Submodule.span 𝕜 {z | ∃ a b, R (p a) b = z}

end

section

variable {I V A B C : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
  (X : I → V) (R : A →ₗ[ℂ] B →ₗ[ℂ] C)

/-- The input radicals vanish and the values span the output. -/
def Concise : Prop :=
  (∀ a, (∀ b, R a b = 0) → a = 0) ∧ (∀ b, (∀ a, R a b = 0) → b = 0) ∧
    thirdSupport R LinearMap.id = ⊤

end

section

variable {𝕜 I V A B C : Type} [Field 𝕜] [Fintype I]
  [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
  [AddCommGroup A] [Module 𝕜 A] [FiniteDimensional 𝕜 A]
  [AddCommGroup B] [Module 𝕜 B]
  [AddCommGroup C] [Module 𝕜 C] [FiniteDimensional 𝕜 C]
  {X Y : I → V} {R : A →ₗ[𝕜] B →ₗ[𝕜] C}

/-- The lists need not span, and projective directions may repeat.
The second input space of the catalyst may have arbitrary dimension. -/
theorem isomorphism (hX : ∀ i, X i ≠ 0) (hY : ∀ i, Y i ≠ 0) (hR : R ≠ 0) :
    LocalEquiv (mixed X R) (mixed Y R) ↔ ProjectiveEquivOver 𝕜 X Y :=
  ATG.Cancellation.mixed_iff_projective_over hX hY hR

end

section

variable {𝕜 : Type} [Field 𝕜] {I V : Type} [Fintype I]
  [AddCommGroup V] [Module 𝕜 V]

variable [FiniteDimensional 𝕜 V]

/-- Local equivalence of the two records alone recovers the same projective data. -/
theorem bare {X Y : I → V}
    (hX : ∀ i, X i ≠ 0) (hY : ∀ i, Y i ≠ 0) :
    LocalEquiv (labelledOver 𝕜 X) (labelledOver 𝕜 Y) ↔ ProjectiveEquivOver 𝕜 X Y :=
  ATG.Cancellation.labelled_iff_projective hX hY

end

section

variable {I V A B C : Type} [Fintype I]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
  [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
  {X Y : I → V} {R : A →ₗ[ℂ] B →ₗ[ℂ] C}

/-- With a simple target at equal column rank the source must be simple too.
Unless the lists agree projectively, the eigenvalue space grows strictly. -/
theorem strict_growth (hx : ∀ i, X i ≠ 0) (hy : Simple Y) (hr : R ≠ 0)
    (he : finrank ℂ (span ℂ (Set.range X)) = finrank ℂ (span ℂ (Set.range Y)))
    (d : Degenerates (mixed X R) (mixed Y R)) :
    Simple X ∧ (ProjectiveEquiv X Y ∨ finrank ℂ (lineAlgebra X) < finrank ℂ (lineAlgebra Y)) :=
  let h := ATG.Cancellation.Multi.strict_simple_target hx hy hr he d
  ⟨h.1, h.2.2⟩

/-- A concise catalyst with no nontrivial central projection cancels even
for one-term degenerations of simple lists with spanning target. -/
theorem central (hx : Simple X) (hy : Simple Y)
    (hs : Submodule.span ℂ (Set.range Y) = ⊤)
    (hr : R ≠ 0) (hR : Concise R) (hC : ∀ u, CentralProj R u → u = 0 ∨ u = LinearMap.id) :
    Degenerates (mixed X R) (mixed Y R) ↔ Degenerates (labelled X) (labelled Y) :=
  ATG.Cancellation.mixed_iff_labelled_of_central hx hy hs hr hR hC

end

/-- Choose the two lists before q and r. An extra rank-r pairing for
positive r does not alter the divisibility test. At q = 0 both tensors vanish. -/
theorem divisibility {m : ℕ} (hm : 2 ≤ m) :
    ∃ X Y : Fin (8*m^2-2) → Fin (8*m^2-4*m) → ℂ, Simple X ∧ Simple Y ∧
      span ℂ (Set.range X) = ⊤ ∧ span ℂ (Set.range Y) = ⊤ ∧
      finrank ℂ (lineAlgebra X) = 2*m-1 ∧ finrank ℂ (lineAlgebra Y) = 4*m-2 ∧
      ¬Degenerates (labelled X) (labelled Y) ∧
      (∀ q, Degenerates (mixed X (ghz q)) (mixed Y (ghz q)) ↔ m ∣ q) ∧
      ∀ q r, 0 < r → (Degenerates (mixed X (ghzDot q r)) (mixed Y (ghzDot q r)) ↔ m ∣ q) :=
  ATG.Cancellation.GHZ.standard_divisor hm

/-- One pair on thirty labels works in all even dimensions and no odd dimension. -/
theorem parity :
    ∃ X Y : Fin 30 → Fin 24 → ℂ, Simple X ∧ Simple Y ∧
      span ℂ (Set.range X) = ⊤ ∧ span ℂ (Set.range Y) = ⊤ ∧
      finrank ℂ (lineAlgebra X) = 3 ∧ finrank ℂ (lineAlgebra Y) = 6 ∧
      ¬Degenerates (labelled X) (labelled Y) ∧
      (∀ q, Degenerates (mixed X (ghz q)) (mixed Y (ghz q)) ↔ Even q) ∧
      Degenerates (mixed X (ghz 2)) (mixed Y (ghz 2)) ∧
      ¬Degenerates (mixed X (ghz 3)) (mixed Y (ghz 3)) ∧
      Degenerates (mixed X (ghz 4)) (mixed Y (ghz 4)) :=
  ATG.Cancellation.GHZ.thirty

end ATGReview.Cancellation
