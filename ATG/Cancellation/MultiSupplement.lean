module

public import ATG.Cancellation.MultiMultiplicity
public import ATG.Cancellation.Profiles

/-! Incidence tests, coordinate supports, and minimum central projections. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Module
open scoped TensorProduct

variable {𝕜 I J V A B C : Type} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup A] [Module 𝕜 A] [AddCommGroup B] [Module 𝕜 B]
  [AddCommGroup C] [Module 𝕜 C]

theorem probe_iff_mem {Z P : I → V} {U : I → Submodule 𝕜 C} (hp : ∀ i, P i ≠ 0) :
    Probe Z P U ↔ ∀ k, ∃ f : V →ₗ[𝕜] V ⊗[𝕜] C, f (Z k) ≠ 0 ∧
      ∀ i, f (Z i) ∈ (U i).map (TensorProduct.mk 𝕜 V C (P i)) := by
  constructor
  · intro h k
    obtain ⟨f,u,hu,he⟩ := h k
    refine ⟨f,?_,fun i => ⟨u i,(he i).1,(he i).2.symm⟩⟩
    rw [(he k).2]
    exact pure_ne_zero (hp k) hu
  · intro h k
    obtain ⟨f,hf,he⟩ := h k
    choose u hu he' using fun i => Submodule.mem_map.mp (he i)
    refine ⟨f,u,fun hz => hf ?_,fun i => ⟨hu i,(he' i).symm⟩⟩
    rw [← he' k,hz,map_zero]

theorem coordinate_zeros (a : J → I) (α β : I → J → 𝕜) (c : I → I → 𝕜)
    (hc : ∀ i, c i i ≠ 0)
    (he : ∀ i b k, α i b * c k (a b) = β i b * c k i) (i : I) (b : J) :
    α i b = 0 ↔ β i b = 0 := by
  constructor
  · intro h
    exact (mul_eq_zero.mp ((he i b i).symm.trans (by rw [h,zero_mul]))).resolve_right (hc i)
  · intro h
    exact (mul_eq_zero.mp ((he i b (a b)).trans (by rw [h,zero_mul]))).resolve_right (hc _)

variable {R : A →ₗ[𝕜] B →ₗ[𝕜] C} {U W : Submodule 𝕜 C}

theorem supportCount_pos_of_ne_bot [FiniteDimensional 𝕜 A] (p : End 𝕜 A)
    (h : thirdSupport R p ≠ ⊥) : 0 < supportCount R (thirdSupport R p) := by
  obtain ⟨a,b,hb⟩ := third_ne_bot.mp h
  apply Nat.sub_pos_of_lt
  apply Submodule.finrank_lt_finrank_of_lt
  refine ⟨fun _ ha c => (show (⊥ : Submodule 𝕜 C) ≤ thirdSupport R p from bot_le)
    (ha c),fun hle => ?_⟩
  have ha : p a ∈ leftOn R (thirdSupport R p) := fun c => third_mem R p a c
  exact hb (hle ha b)

theorem scaled_adjoint {x y : V} (hy : y ≠ 0) {t : 𝕜} (he : x = t • y)
    (F : End 𝕜 A) (G : End 𝕜 B)
    (h : ∀ a b, x ⊗ₜ[𝕜] R (F a) b = y ⊗ₜ[𝕜] R a (G b)) : AdjointPair R (t • F) G := by
  intro a b
  apply column_injective (𝕜 := 𝕜) hy
  change y ⊗ₜ[𝕜] R ((t • F) a) b = y ⊗ₜ[𝕜] R a (G b)
  simpa only [LinearMap.smul_apply, map_smul, he, TensorProduct.smul_tmul] using h a b

theorem disjoint_directions {x y : V} (h : ¬ onLine 𝕜 x y) :
    Disjoint (LinearMap.range (TensorProduct.mk 𝕜 V C x))
      (LinearMap.range (TensorProduct.mk 𝕜 V C y)) := by
  apply disjoint_iff.mpr
  apply bot_unique
  rintro z ⟨⟨a,rfl⟩,⟨b,hb⟩⟩
  have ha : a = 0 := by
    by_contra hn
    exact h (onLine_of_tmul hn hb.symm)
  simp [ha]

variable [FiniteDimensional 𝕜 C]

theorem minSupport_inf_lt (hu : MinSupport R U) (hw : MinSupport R W) (hd : U ≠ W) :
    finrank 𝕜 (U ⊓ W : Submodule 𝕜 C) < finrank 𝕜 U := by
  apply Submodule.finrank_lt_finrank_of_lt
  exact ⟨inf_le_left,fun he => hd (Submodule.eq_of_le_of_finrank_le (he.trans inf_le_right)
    (by
      obtain ⟨p,hp,hU⟩ := hu.2.1
      have hh := hw.2.2 p hp (hU.symm ▸ hu.1)
      rwa [hU] at hh))⟩

theorem third_comp_minSupport_eq_bot {p q : End 𝕜 A} (hp : CentralProj R p)
    (hq : CentralProj R q) (hu : MinSupport R (thirdSupport R p))
    (hw : MinSupport R (thirdSupport R q)) (hd : thirdSupport R p ≠ thirdSupport R q) :
    thirdSupport R (p.comp q) = ⊥ := by
  by_contra hn
  exact (minSupport_inf_lt hu hw hd).not_ge ((hu.2.2 _ (central_comp hp hq) hn).trans
    (Submodule.finrank_mono (third_comp_le hp)))

theorem independent_representatives (p : J → End 𝕜 A)
    (hp : ∀ j, CentralProj R (p j)) (hu : ∀ j, MinSupport R (thirdSupport R (p j)))
    (hi : Function.Injective (fun j => thirdSupport R (p j))) : LinearIndependent 𝕜 p := by
  refine linearIndependent_iff'.mpr fun s f h k hk => ?_
  obtain ⟨a,b,hn⟩ := third_ne_bot.mp (hu k).1
  have hv := congrArg (fun F : End 𝕜 A => R (F (p k a)) b) h
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_sum,
    map_zero,map_smul] at hv
  rw [Finset.sum_eq_single_of_mem k hk] at hv
  · rw [(hp k).2.1] at hv
    exact (smul_eq_zero.mp hv).resolve_right hn
  · intro j _ hj
    rw [minSupport_orthogonal (hu j) (hu k) (fun he => hj (hi he))
      (hp j) (hp k) rfl rfl,smul_zero]

theorem minSupport_rank_mixed [Fintype I] [FiniteDimensional 𝕜 V] {X : I → V}
    (hx : ∀ i, X i ≠ 0) {D : Submodule 𝕜 (V ⊗[𝕜] C)}
    (hd : MinSupport (mixed X R) D) (hu : MinSupport R U) : finrank 𝕜 D = finrank 𝕜 U := by
  obtain ⟨i,W,hw,rfl⟩ := (minSupport_mixed hx).mp hd
  rw [column_finrank (hx i)]
  obtain ⟨p,hp,hU⟩ := hu.2.1
  obtain ⟨q,hq,hW⟩ := hw.2.1
  have h₁ := hw.2.2 p hp (hU.symm ▸ hu.1)
  have h₂ := hu.2.2 q hq (hW.symm ▸ hw.1)
  rw [hU] at h₁
  rw [hW] at h₂
  exact le_antisymm h₁ h₂


theorem minimum_summand [Fintype I] [DecidableEq I] [FiniteDimensional 𝕜 V] {X : I → V}
    (hx : ∀ i, X i ≠ 0) (p : End 𝕜 (I → A)) (hp : CentralProj (mixed X R) p)
    (hm : MinSupport (mixed X R) (thirdSupport (mixed X R) p))
    (i : I) (hi : thirdSupport R (diagAt i p) ≠ ⊥) :
    (thirdSupport R (diagAt i p)).map (TensorProduct.mk 𝕜 V C (X i)) =
      thirdSupport (mixed X R) p := by
  obtain ⟨_,U,hu,_⟩ := (minSupport_mixed hx).mp hm
  apply Submodule.eq_of_le_of_finrank_le (third_diag_le X R p i)
  rw [minSupport_rank_mixed hx hm hu,column_finrank (hx i)]
  exact hu.2.2 _ (central_diag_nonzero hx hp i) hi

omit [FiniteDimensional 𝕜 C] in
theorem off_diagonal_equation [Fintype I] [DecidableEq I] {X : I → V}
    {F : End 𝕜 (I → A)} {G : End 𝕜 (I → B)} (h : AdjointPair (mixed X R) F G)
    (i j : I) (a : A) (b : B) :
    X i ⊗ₜ[𝕜] R (F (Pi.single j a) i) b = X j ⊗ₜ[𝕜] R a (G (Pi.single i b) j) := by
  have hh := h (Pi.single j a) (Pi.single i b)
  rwa [mixed_single_right,mixed_single_left] at hh

theorem projective_empty [IsEmpty I] (X Y : I → V) : ProjectiveEquivOver 𝕜 X Y :=
  ⟨Equiv.refl _,LinearEquiv.refl 𝕜 _,fun i => isEmptyElim i⟩

end ATG.Cancellation
