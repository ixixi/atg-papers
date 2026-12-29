module

public import ATG.Cancellation.MultiTensor

/-! Regrouping the three pairs of legs, including the two label coordinates. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Module TensorProduct

variable {𝕜 I V A B C D : Type} [Field 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup A] [Module 𝕜 A]
  [AddCommGroup B] [Module 𝕜 B] [AddCommGroup C] [Module 𝕜 C]
  [AddCommGroup D] [Module 𝕜 D]

def pairLegs :
    ((A ⊗[𝕜] B) ⊗[𝕜] (C ⊗[𝕜] D)) ≃ₗ[𝕜] ((A ⊗[𝕜] C) ⊗[𝕜] (B ⊗[𝕜] D)) :=
  ((TensorProduct.assoc 𝕜 A B (C ⊗[𝕜] D)).trans
    (TensorProduct.congr (LinearEquiv.refl 𝕜 A)
      (((TensorProduct.assoc 𝕜 B C D).symm.trans
        (TensorProduct.congr (TensorProduct.comm 𝕜 B C) (LinearEquiv.refl 𝕜 D))).trans
          (TensorProduct.assoc 𝕜 C B D)))).trans (TensorProduct.assoc 𝕜 A C (B ⊗[𝕜] D)).symm

@[simp] theorem pairLegs_pure (a : A) (b : B) (c : C) (d : D) :
    pairLegs ((a ⊗ₜ[𝕜] b) ⊗ₜ[𝕜] (c ⊗ₜ[𝕜] d)) = (a ⊗ₜ[𝕜] c) ⊗ₜ[𝕜] (b ⊗ₜ[𝕜] d) := by
  simp [pairLegs]

/-- A label covector times an auxiliary covector acts on a list of inputs. -/
def dualLabel :
    (Dual 𝕜 (I → 𝕜) ⊗[𝕜] Dual 𝕜 A) →ₗ[𝕜] Dual 𝕜 (I → A) :=
  TensorProduct.lift (LinearMap.mk₂ 𝕜
    (fun (l : Dual 𝕜 (I → 𝕜)) (m : Dual 𝕜 A) =>
      l.comp (LinearMap.pi (fun i => m.comp (LinearMap.proj i))))
    (by intros; rfl)
    (by intros; rfl)
    (by
      intro l m n
      ext a
      exact map_add l (fun i => m (a i)) (fun i => n (a i)))
    (by
      intro r l m
      ext a
      exact map_smul l r (fun i => m (a i))))

@[simp] theorem dualLabel_pure (l : Dual 𝕜 (I → 𝕜)) (m : Dual 𝕜 A) (a : I → A) :
    dualLabel (l ⊗ₜ[𝕜] m) a = l (fun i => m (a i)) := rfl

variable [Fintype I]

theorem dualLabel_surjective :
    Function.Surjective (dualLabel (𝕜 := 𝕜) (I := I) (A := A)) := by
  classical
  intro l
  refine ⟨∑ i, LinearMap.proj i ⊗ₜ[𝕜] l.comp (LinearMap.single 𝕜 (fun _ : I => A) i),?_⟩
  apply LinearMap.ext
  intro a
  rw [map_sum,LinearMap.sum_apply]
  change (∑ i, l (Pi.single i (a i))) = l a
  rw [← map_sum,Finset.univ_sum_single]

variable [FiniteDimensional 𝕜 A] [FiniteDimensional 𝕜 B]

def dualLabelEquiv :
    (Dual 𝕜 (I → 𝕜) ⊗[𝕜] Dual 𝕜 A) ≃ₗ[𝕜] Dual 𝕜 (I → A) :=
  LinearEquiv.ofBijective dualLabel (by
    refine ⟨?_,dualLabel_surjective⟩
    have h := LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (K := 𝕜) (V := Dual 𝕜 (I → 𝕜) ⊗[𝕜] Dual 𝕜 A) (V₂ := Dual 𝕜 (I → A))
      (by simp [Dual,Module.finrank_tensorProduct,Module.finrank_pi_fintype])
      (f := dualLabel)
    exact h.mpr dualLabel_surjective)

/-- Reordering a product of tensors is a linear isomorphism, including the two
dual label identifications. -/
def groupedTensor :
    (ThreeTensor 𝕜 (I → 𝕜) (I → 𝕜) V ⊗[𝕜] ThreeTensor 𝕜 A B C) ≃ₗ[𝕜]
      ThreeTensor 𝕜 (I → A) (I → B) (V ⊗[𝕜] C) :=
  pairLegs.trans (TensorProduct.congr
    (pairLegs.trans (TensorProduct.congr dualLabelEquiv dualLabelEquiv))
    (LinearEquiv.refl 𝕜 _))

@[simp] theorem groupedTensor_pure (l m : Dual 𝕜 (I → 𝕜)) (v : V)
    (p : Dual 𝕜 A) (q : Dual 𝕜 B) (c : C) :
    groupedTensor (((l ⊗ₜ[𝕜] m) ⊗ₜ[𝕜] v) ⊗ₜ[𝕜] ((p ⊗ₜ[𝕜] q) ⊗ₜ[𝕜] c)) =
      (dualLabel (l ⊗ₜ[𝕜] p) ⊗ₜ[𝕜] dualLabel (m ⊗ₜ[𝕜] q)) ⊗ₜ[𝕜] (v ⊗ₜ[𝕜] c) := by
  simp only [groupedTensor,LinearEquiv.trans_apply,pairLegs_pure,TensorProduct.congr_tmul,
    LinearEquiv.refl_apply]
  rfl

theorem tensorEval_diagonal (i : I) (v : V) (z : ThreeTensor 𝕜 A B C) (a : I → A) (b : I → B) :
    tensorEval (groupedTensor (((LinearMap.proj i ⊗ₜ[𝕜] LinearMap.proj i) ⊗ₜ[𝕜] v) ⊗ₜ[𝕜] z)) a b =
      v ⊗ₜ[𝕜] tensorEval z (a i) (b i) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp [tmul_add,hx,hy]
  | tmul t c =>
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp [add_tmul,tmul_add,hx,hy]
    | tmul p q => simp [TensorProduct.tmul_smul]

theorem tensorEval_grouped (X : I → V) (z : ThreeTensor 𝕜 A B C) :
    tensorEval (groupedTensor (labelTensor 𝕜 X ⊗ₜ[𝕜] z)) = mixed X (tensorEval z) := by
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  simp only [labelTensor,TensorProduct.sum_tmul,map_sum,LinearMap.sum_apply,
    tensorEval_diagonal,mixed_apply]

end ATG.Cancellation
