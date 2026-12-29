module

public import ATG.Cancellation.Mixed
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The third-leg supports of central projections. The identities are tested after applying
the tensor, so no nondegeneracy of either input is required. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

variable {A B C : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C]

def AdjointPair (R : A →ₗ[ℂ] B →ₗ[ℂ] C) (p : Module.End ℂ A) (q : Module.End ℂ B) : Prop :=
  ∀ a b, R (p a) b = R a (q b)

/-- A central idempotent modulo the left radical. -/
def CentralProj (R : A →ₗ[ℂ] B →ₗ[ℂ] C) (p : Module.End ℂ A) : Prop :=
  (∃ q, AdjointPair R p q) ∧ (∀ a b, R (p (p a)) b = R (p a) b) ∧
    ∀ u v, AdjointPair R u v → ∀ a b, R (p (u a)) b = R (p a) (v b)

/-- The third support after applying a left endomorphism. -/
def thirdSupport (R : A →ₗ[ℂ] B →ₗ[ℂ] C) (p : Module.End ℂ A) : Submodule ℂ C :=
  Submodule.span ℂ {z | ∃ a b, R (p a) b = z}

variable {R S : A →ₗ[ℂ] B →ₗ[ℂ] C} {p u : Module.End ℂ A}

theorem central_id (R : A →ₗ[ℂ] B →ₗ[ℂ] C) : CentralProj R LinearMap.id :=
  ⟨⟨LinearMap.id, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ h => h⟩

theorem central_comp (hp : CentralProj R p) (hu : CentralProj R u) :
    CentralProj R (p.comp u) := by
  obtain ⟨q, hq⟩ := hp.1
  obtain ⟨v, hv⟩ := hu.1
  refine ⟨⟨v.comp q, fun a b => ?_⟩, fun a b => ?_, fun F G h a b => ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hq, hv]
  · change R (p (u (p (u a)))) b = R (p (u a)) b
    rw [hp.2.2 u v hv, hp.2.1, ← hp.2.2 u v hv, hq, hu.2.1]
    exact (hq _ _).symm
  · change R (p (u (F a))) b = R (p (u a)) (G b)
    have hc := hu.2.2 F G h (p a) b
    rw [hv, h, hv] at hc
    rw [hp.2.2 u v hv, hp.2.2 F G h, hc, hp.2.2 u v hv]

theorem third_mem (R : A →ₗ[ℂ] B →ₗ[ℂ] C) (p : Module.End ℂ A) (a : A) (b : B) :
    R (p a) b ∈ thirdSupport R p := Submodule.subset_span ⟨a, b, rfl⟩

theorem third_ne_bot : thirdSupport R p ≠ ⊥ ↔ ∃ a b, R (p a) b ≠ 0 := by
  constructor
  · intro h
    by_contra! h0
    apply h
    apply bot_unique
    apply Submodule.span_le.mpr
    rintro z ⟨a, b, rfl⟩
    exact h0 a b
  · rintro ⟨a, b, hab⟩ h
    exact hab (show R (p a) b ∈ (⊥ : Submodule ℂ C) from h ▸ third_mem R p a b)

theorem third_comp_le (hp : CentralProj R p) :
    thirdSupport R (p.comp u) ≤ thirdSupport R p ⊓ thirdSupport R u := by
  obtain ⟨q, hq⟩ := hp.1
  apply Submodule.span_le.mpr
  rintro z ⟨a, b, rfl⟩
  refine ⟨third_mem R p (u a) b, ?_⟩
  rw [LinearMap.comp_apply, hq]
  exact third_mem R u a (q b)

variable {α : A ≃ₗ[ℂ] A} {β : B ≃ₗ[ℂ] B} {γ : C ≃ₗ[ℂ] C}

theorem adjoint_transport (h : ∀ a b, γ (R a b) = S (α a) (β b))
    {q : Module.End ℂ B} (hp : AdjointPair R p q) :
    AdjointPair S (α.conj p) (β.conj q) := by
  intro a b
  obtain ⟨x, rfl⟩ := α.surjective a
  obtain ⟨y, rfl⟩ := β.surjective b
  simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, ← h, hp x y]

theorem central_transport (h : ∀ a b, γ (R a b) = S (α a) (β b))
    (hp : CentralProj R p) : CentralProj S (α.conj p) := by
  obtain ⟨q, hq⟩ := hp.1
  refine ⟨⟨β.conj q, adjoint_transport h hq⟩, ?_, ?_⟩
  · intro a b
    obtain ⟨x, rfl⟩ := α.surjective a
    obtain ⟨y, rfl⟩ := β.surjective b
    simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, ← h, hp.2.1]
  · intro F G hFG a b
    have hi : ∀ x y, γ.symm (S x y) = R (α.symm x) (β.symm y) := by
      intro x y
      apply γ.injective
      simp [h]
    have hh := adjoint_transport hi hFG
    have hx := hp.2.2 _ _ hh (α.symm a) (β.symm b)
    simpa only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, h,
      LinearEquiv.apply_symm_apply] using congrArg γ hx

theorem third_transport (h : ∀ a b, γ (R a b) = S (α a) (β b)) (p : Module.End ℂ A) :
    (thirdSupport R p).map γ.toLinearMap = thirdSupport S (α.conj p) := by
  unfold thirdSupport
  rw [Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨a, b, rfl⟩, rfl⟩
    exact ⟨α a, β b, by simp [h]⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨_, ⟨α.symm a, β.symm b, rfl⟩, by simp [h]⟩

end ATG.Cancellation
