module

public import ATG.Cancellation.GhzCorrect
public import ATG.Cancellation.Central
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! The center of the adjoint pairs as a moving subspace. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation.Moving

open Module Filter
open scoped Topology

variable {A B C : Type}
  [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
  [AddCommGroup C] [Module ℂ C]

abbrev Pair (A B : Type) [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] := (A →L[ℂ] A) × (B →L[ℂ] B)

def adj (T : A →ₗ[ℂ] B →ₗ[ℂ] C) : Submodule ℂ (Pair A B) where
  carrier := {p | AdjointPair T p.1.toLinearMap p.2.toLinearMap}
  zero_mem' := by intro a b; simp
  add_mem' := by
    intro p q hp hq a b
    change T (p.1 a + q.1 a) b = T a (p.2 b + q.2 b)
    rw [map_add,LinearMap.add_apply,map_add]
    exact congrArg₂ (· + ·) (hp a b) (hq a b)
  smul_mem' := by
    intro c p hp a b
    change T (c • p.1 a) b = T a (c • p.2 b)
    rw [map_smul,LinearMap.smul_apply,map_smul]
    exact congrArg (c • ·) (hp a b)

def center (T : A →ₗ[ℂ] B →ₗ[ℂ] C) : Submodule ℂ (Pair A B) where
  carrier := {p | p ∈ adj T ∧ ∀ q ∈ adj T, Commute p q}
  zero_mem' := ⟨(adj T).zero_mem,fun _ _ => Commute.zero_left _⟩
  add_mem' := fun {_ _} hp hq => ⟨(adj T).add_mem hp.1 hq.1,
    fun r hr => (hp.2 r hr).add_left (hq.2 r hr)⟩
  smul_mem' := fun c _ hp => ⟨(adj T).smul_mem c hp.1,fun r hr => (hp.2 r hr).smul_left c⟩

variable {T : A →ₗ[ℂ] B →ₗ[ℂ] C}

theorem one_mem (T : A →ₗ[ℂ] B →ₗ[ℂ] C) : 1 ∈ center T :=
  ⟨fun _ _ => rfl,fun _ _ => Commute.one_left _⟩

theorem center_mul {p q : Pair A B} (hp : p ∈ center T) (hq : q ∈ center T) :
    p*q ∈ center T := by
  refine ⟨?_,fun u hu => (hp.2 u hu).mul_left (hq.2 u hu)⟩
  intro a b
  change T (p.1 (q.1 a)) b = T a ((p*q).2 b)
  rw [(hp.2 q hq.1).eq]
  exact (hp.1 (q.1 a) b).trans (hq.1 a (p.2 b))

theorem center_step (T : A →ₗ[ℂ] B →ₗ[ℂ] C) (p : Pair A B) (hp : p ∈ center T) :
    step p ∈ center T :=
  (center T).sub_mem hp (center_mul ((center T).sub_mem ((center T).add_mem hp hp) (one_mem T))
    ((center T).sub_mem (center_mul hp hp) hp))

variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]

theorem central_left {p : Pair A B} (hp : p ∈ center T) (he : p*p = p) :
    CentralProj T p.1.toLinearMap := by
  refine ⟨⟨p.2.toLinearMap,hp.1⟩,fun a b => ?_,fun u v huv a b => ?_⟩
  · change T ((p*p).1 a) b = T (p.1 a) b
    rw [he]
  · let q : Pair A B := (LinearMap.toContinuousLinearMap u,LinearMap.toContinuousLinearMap v)
    change T ((p*q).1 a) b = T (p.1 a) (v b)
    rw [(hp.2 q huv).eq]
    exact huv _ _

section Limit
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]

def Converges (T : ℕ → A →ₗ[ℂ] B →ₗ[ℂ] D) (S : A →ₗ[ℂ] B →ₗ[ℂ] D) : Prop :=
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (a : ℕ → A) (x : A) (b : ℕ → B) (y : B),
    Tendsto a atTop (𝓝 x) → Tendsto b atTop (𝓝 y) →
      Tendsto (fun n => T (φ n) (a n) (b n)) atTop (𝓝 (S x y))

variable {U : ℕ → A →ₗ[ℂ] B →ₗ[ℂ] D} {W : A →ₗ[ℂ] B →ₗ[ℂ] D}

omit [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] in
theorem Converges.adj_upper (h : Converges U W) :
    Upper (fun n => adj (U n)) (adj W) := by
  intro φ hφ p hp q hq a b
  have ha : Continuous (fun z : Pair A B => z.1 a) := continuous_fst.clm_apply continuous_const
  have hb : Continuous (fun z : Pair A B => z.2 b) := continuous_snd.clm_apply continuous_const
  have h1 := h φ hφ _ _ _ _ ((ha.tendsto q).comp hq)
    (tendsto_const_nhds (x := b))
  have h2 := h φ hφ _ _ _ _ (tendsto_const_nhds (x := a))
    ((hb.tendsto q).comp hq)
  exact tendsto_nhds_unique h1 (h2.congr' (Eventually.of_forall fun n => (hp n a b).symm))

theorem Converges.center_upper (h : Converges U W)
    (hd : ∀ n, finrank ℂ (adj (U n)) = finrank ℂ (adj W)) :
    Upper (fun n => center (U n)) (center W) := by
  intro φ hφ p hp q hq
  refine ⟨h.adj_upper φ hφ p (fun n => (hp n).1) q hq,?_⟩
  intro a ha
  obtain ⟨b,hb,ht⟩ := h.adj_upper.lift hd a ha
  have ht' := ht.comp hφ.tendsto_atTop
  exact tendsto_nhds_unique (hq.mul ht') ((ht'.mul hq).congr'
    (Eventually.of_forall fun n => ((hp n).2 _ (hb (φ n))).eq.symm))

end Limit
end ATG.Cancellation.Moving
