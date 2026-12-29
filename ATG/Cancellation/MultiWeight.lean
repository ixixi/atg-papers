module

public import ATG.Cancellation.SupportTransport

/-! The dimension of the left input supported on a subspace counts its multiplicity. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Module
open scoped TensorProduct

variable {𝕜 I V A B C : Type} [Field 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup A] [Module 𝕜 A]
  [AddCommGroup B] [Module 𝕜 B] [AddCommGroup C] [Module 𝕜 C]
  {R S : A →ₗ[𝕜] B →ₗ[𝕜] C}

def leftOn (R : A →ₗ[𝕜] B →ₗ[𝕜] C) (W : Submodule 𝕜 C) : Submodule 𝕜 A where
  carrier := {a | ∀ b, R a b ∈ W}
  add_mem' := by
    intro x y hx hy b
    simpa only [map_add, LinearMap.add_apply] using W.add_mem (hx b) (hy b)
  zero_mem' := by intro b; simp
  smul_mem' := by
    intro t x hx b
    simpa only [map_smul, LinearMap.smul_apply] using W.smul_mem t (hx b)

/-- Subtract the left radical, including when the catalyst is not concise. -/
def supportCount (R : A →ₗ[𝕜] B →ₗ[𝕜] C) (W : Submodule 𝕜 C) : ℕ :=
  finrank 𝕜 (leftOn R W) - finrank 𝕜 (leftOn R ⊥)

theorem leftOn_transport {α : A ≃ₗ[𝕜] A} {β : B ≃ₗ[𝕜] B} {γ : C ≃ₗ[𝕜] C}
    (h : ∀ a b, γ (R a b) = S (α a) (β b)) (W : Submodule 𝕜 C) :
    (leftOn R W).map α.toLinearMap = leftOn S (W.map γ.toLinearMap) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩ b
    obtain ⟨c,rfl⟩ := β.surjective b
    exact ⟨_,hy c,h y c⟩
  · intro hx
    obtain ⟨y,rfl⟩ := α.surjective x
    refine ⟨y,fun b => ?_,rfl⟩
    obtain ⟨w,hw,he⟩ := hx (β b)
    exact γ.injective (he.trans (h y b).symm) ▸ hw

theorem supportCount_transport {α : A ≃ₗ[𝕜] A} {β : B ≃ₗ[𝕜] B} {γ : C ≃ₗ[𝕜] C}
    (h : ∀ a b, γ (R a b) = S (α a) (β b)) (W : Submodule 𝕜 C) :
    supportCount S (W.map γ.toLinearMap) = supportCount R W := by
  have hz := leftOn_transport h ⊥
  rw [Submodule.map_bot] at hz
  rw [supportCount, supportCount, ← hz, ← leftOn_transport h, α.finrank_map_eq, α.finrank_map_eq]

variable [FiniteDimensional 𝕜 A]

theorem supportCount_add (R : A →ₗ[𝕜] B →ₗ[𝕜] C) (W : Submodule 𝕜 C) :
    supportCount R W + finrank 𝕜 (leftOn R ⊥) = finrank 𝕜 (leftOn R W) :=
  Nat.sub_add_cancel (Submodule.finrank_mono (show leftOn R ⊥ ≤ leftOn R W from
    fun _ ha b => (show (⊥ : Submodule 𝕜 C) ≤ W from bot_le) (ha b)))

theorem supportCount_pos {W : Submodule 𝕜 C} (h : MinSupport R W) : 0 < supportCount R W := by
  obtain ⟨p,_,he⟩ := h.2.1
  obtain ⟨a,b,hb⟩ := third_ne_bot.mp (show thirdSupport R p ≠ ⊥ from he.symm ▸ h.1)
  apply Nat.sub_pos_of_lt
  apply Submodule.finrank_lt_finrank_of_lt
  refine ⟨fun _ ha c => (show (⊥ : Submodule 𝕜 C) ≤ W from bot_le) (ha c),fun hle => ?_⟩
  have ha : p a ∈ leftOn R W := fun c => he ▸ third_mem R p a c
  exact hb (hle ha b)

variable [Fintype I]

omit [FiniteDimensional 𝕜 A] in
theorem leftOn_mixed (X : I → V) (R : A →ₗ[𝕜] B →ₗ[𝕜] C)
    (W : Submodule 𝕜 (V ⊗[𝕜] C)) (a : I → A) :
    a ∈ leftOn (mixed X R) W ↔
      ∀ i, a i ∈ leftOn R (W.comap (TensorProduct.mk 𝕜 V C (X i))) := by
  classical
  constructor
  · intro ha i b
    have he := ha (Pi.single i b)
    rw [mixed_single_right] at he
    exact he
  · intro ha b
    rw [mixed_apply]
    exact Submodule.sum_mem W fun i _ => ha i (b i)

theorem leftOn_finrank (X : I → V) (R : A →ₗ[𝕜] B →ₗ[𝕜] C) (W : Submodule 𝕜 (V ⊗[𝕜] C)) :
    finrank 𝕜 (leftOn (mixed X R) W) =
      ∑ i, finrank 𝕜 (leftOn R (W.comap (TensorProduct.mk 𝕜 V C (X i)))) := by
  let e : leftOn (mixed X R) W ≃ₗ[𝕜]
      (∀ i, leftOn R (W.comap (TensorProduct.mk 𝕜 V C (X i)))) :=
    { toFun := fun a i => ⟨a.val i,(leftOn_mixed X R W a.val).mp a.property i⟩
      invFun := fun a => ⟨fun i => (a i).val,(leftOn_mixed X R W _).mpr fun i => (a i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]

theorem supportCount_mixed {X : I → V} (hx : ∀ i, X i ≠ 0) (R : A →ₗ[𝕜] B →ₗ[𝕜] C)
    (W : Submodule 𝕜 (V ⊗[𝕜] C)) :
    supportCount (mixed X R) W =
      ∑ i, supportCount R (W.comap (TensorProduct.mk 𝕜 V C (X i))) := by
  have hz (i : I) : (⊥ : Submodule 𝕜 (V ⊗[𝕜] C)).comap (TensorProduct.mk 𝕜 V C (X i)) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (column_injective (hx i))
  apply Nat.add_right_cancel (m := finrank 𝕜 (leftOn (mixed X R) ⊥))
  rw [supportCount_add, leftOn_finrank, leftOn_finrank, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [hz,supportCount_add]

end ATG.Cancellation
