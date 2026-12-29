module

public import ATG.Cancellation.Central
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Label blocks of adjoints, with off-diagonal blocks evaluated only through R. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open scoped TensorProduct

variable {I V A B C : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]

theorem column_injective {x : V} (hx : x ≠ 0) :
    Function.Injective (TensorProduct.mk ℂ V C x) := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ hx
  intro a b hab
  simpa [hf] using congrArg (fun z => TensorProduct.lid ℂ C
    (TensorProduct.map f (LinearMap.id : C →ₗ[ℂ] C) z)) hab

theorem column_disjoint {X : I → V} (hX : Simple X) {i j : I} (hij : i ≠ j)
    {a b : C} (h : X i ⊗ₜ[ℂ] a = X j ⊗ₜ[ℂ] b) : a = 0 := by
  by_contra ha
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ ha
  apply hX.2 i j hij (f b)
  simpa [hf] using congrArg (fun z => TensorProduct.rid ℂ V
    (TensorProduct.map (LinearMap.id : V →ₗ[ℂ] V) f z)) h

variable [DecidableEq I]

def diagAt (i : I) (P : Module.End ℂ (I → A)) : Module.End ℂ A :=
  (LinearMap.proj i).comp (P.comp (LinearMap.single ℂ (fun _ : I => A) i))

def placeAt (i : I) (p : Module.End ℂ A) : Module.End ℂ (I → A) :=
  (LinearMap.single ℂ (fun _ : I => A) i).comp (p.comp (LinearMap.proj i))

@[simp] theorem diagAt_apply (i : I) (P : Module.End ℂ (I → A)) (a : A) :
    diagAt i P a = P (Pi.single i a) i := rfl

@[simp] theorem placeAt_apply (i : I) (p : Module.End ℂ A) (a : I → A) :
    placeAt i p a = Pi.single i (p (a i)) := rfl

variable [Fintype I]
  {X : I → V} {R : A →ₗ[ℂ] B →ₗ[ℂ] C}
  {P : Module.End ℂ (I → A)} {Q : Module.End ℂ (I → B)}

theorem mixed_single_left (X : I → V) (R : A →ₗ[ℂ] B →ₗ[ℂ] C)
    (i : I) (a : A) (b : I → B) :
    mixed X R (Pi.single i a) b = X i ⊗ₜ[ℂ] R a (b i) := by
  rw [mixed_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

theorem mixed_single_right (X : I → V) (R : A →ₗ[ℂ] B →ₗ[ℂ] C)
    (i : I) (a : I → A) (b : B) :
    mixed X R a (Pi.single i b) = X i ⊗ₜ[ℂ] R (a i) b := by
  rw [mixed_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

theorem adjoint_place {p : Module.End ℂ A} {q : Module.End ℂ B}
    (h : AdjointPair R p q) (X : I → V) (i : I) :
    AdjointPair (mixed X R) (placeAt i p) (placeAt i q) := by
  intro a b
  rw [placeAt_apply, placeAt_apply, mixed_single_left, mixed_single_right, h]

theorem adjoint_diag (hX : Simple X) (h : AdjointPair (mixed X R) P Q) (i : I) :
    AdjointPair R (diagAt i P) (diagAt i Q) := by
  intro a b
  have h' := h (Pi.single i a) (Pi.single i b)
  rw [mixed_single_right, mixed_single_left] at h'
  exact column_injective (hX.1 i) h'

theorem adjoint_block_left (hX : Simple X) (h : AdjointPair (mixed X R) P Q)
    (i : I) (a : I → A) (b : B) :
    R (P a i) b = R (diagAt i P (a i)) b := by
  calc
    _ = R (P (∑ j, Pi.single j (a j)) i) b := by rw [Finset.univ_sum_single]
    _ = _ := by
      rw [map_sum, Finset.sum_apply, map_sum, LinearMap.sum_apply, Finset.sum_eq_single i]
      · rfl
      · intro j _ hji
        have h' := h (Pi.single j (a j)) (Pi.single i b)
        rw [mixed_single_right, mixed_single_left] at h'
        exact column_disjoint hX hji.symm h'
      · simp

theorem adjoint_block_right (hX : Simple X) (h : AdjointPair (mixed X R) P Q)
    (i : I) (a : A) (b : I → B) :
    R a (Q b i) = R a (diagAt i Q (b i)) := by
  calc
    _ = R a (Q (∑ j, Pi.single j (b j)) i) := by rw [Finset.univ_sum_single]
    _ = _ := by
      rw [map_sum, Finset.sum_apply, map_sum, Finset.sum_eq_single i]
      · rfl
      · intro j _ hji
        have h' := h (Pi.single i a) (Pi.single j (b j))
        rw [mixed_single_right, mixed_single_left] at h'
        exact column_disjoint hX hji.symm h'.symm
      · simp

end ATG.Cancellation
