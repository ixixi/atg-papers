module

public import ATG.Cancellation.GhzFrames

/-! From moving tensor-product frames to limits of rescaled point configurations. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Filter Module
open scoped TensorProduct Topology

variable {I D V C : Type} [Fintype D] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]

/-- Choose one functional for all basis labels after simultaneous normalization. -/
theorem frame_ratios (a : D → I) (g : ℕ → I → End ℂ C) (H : ℕ → D → I → End ℂ C)
    (s t : D → I → ℂ) (hg : ∀ᶠ n in atTop, ∀ b, g n (a b) ≠ 0)
    (ht : ∀ b i, FrameLimit (fun n => H n b i) (t b i • LinearMap.id))
    (he : ∀ᶠ n in atTop, ∀ b i, (g n (a b)).comp (H n b i) = s b i • g n i) :
    ∃ c : ℕ → I → ℂ, ∀ b i,
      Tendsto (fun n => s b i * c n i / c n (a b)) atTop (𝓝 (t b i)) := by
  obtain ⟨φ,w,Z,hφ,hZ,hw⟩ := Slices.normalized_subseq (fun n b => g n (a b)) hg
  obtain ⟨l,hl⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ) Z hZ
  refine ⟨fun n i => l (g (φ n) i), fun b i => ?_⟩
  have h₁ : FrameLimit (fun n => w n b • g (φ n) (a b)) (Z b) := hw b
  have h₂ : FrameLimit (fun n => H (φ n) b i) (t b i • LinearMap.id) :=
    fun m => (ht b i m).comp hφ.tendsto_atTop
  have h := ((h₁.comp h₂ l).div (h₁ l) (hl b))
  rw [LinearMap.comp_smul, LinearMap.comp_id, map_smul, smul_eq_mul,
    mul_div_cancel_right₀ _ (hl b)] at h
  refine h.congr' ?_
  filter_upwards [hφ.tendsto_atTop.eventually he, (h₁ l).eventually_ne (hl b)] with n hn hz
  rw [Pi.div_apply, LinearMap.smul_comp, hn b i, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  exact mul_div_mul_left _ _ (fun hz' => hz (by rw [hz', zero_smul, map_zero]))

variable [Fintype I]

omit [Fintype I] in
theorem frame_rescaled (B : Basis D ℂ V) (a : D → I) (X Y : I → V)
    (L : D → Dual ℂ V) (c : ℕ → I → ℂ)
    (h : ∀ b i, Tendsto (fun n => L b (X i) * c n i / c n (a b)) atTop
      (𝓝 (B.coord b (Y i)))) :
    ∃ f : ℕ → End ℂ V, ∀ i, FrameLimit (fun n => c n i • f n (X i)) (Y i) := by
  let f (n : ℕ) : End ℂ V := ∑ b, (L b).smulRight ((c n (a b))⁻¹ • B b)
  refine ⟨f, fun i l => ?_⟩
  have ht := tendsto_finsetSum Finset.univ (fun b _ => (h b i).mul_const (l (B b)))
  have he : (∑ b, B.coord b (Y i) * l (B b)) = l (Y i) := by
    simpa only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply] using
      congrArg l (B.sum_repr (Y i))
  rw [he] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  simp only [f, LinearMap.sum_apply, LinearMap.smulRight_apply, Finset.smul_sum, map_sum,
    map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun b _ => by ring

variable [FiniteDimensional ℂ V] [Nontrivial C]

/-- All columns use the given permutation. No invertibility or genericity condition is
imposed on the moving maps. The target columns need only span the ambient space. -/
theorem labelled_of_frames {X Y : I → V} (hy : Submodule.span ℂ (Set.range Y) = ⊤)
    (σ : Equiv.Perm I) (f : ℕ → End ℂ (V ⊗[ℂ] C)) (g : ℕ → I → End ℂ C)
    (h : ∀ i c (l : Dual ℂ (V ⊗[ℂ] C)), Tendsto (fun n => l (f n (X i ⊗ₜ[ℂ] g n i c)))
      atTop (𝓝 (l (Y (σ i) ⊗ₜ[ℂ] c)))) :
    Degenerates (labelled X) (labelled Y) := by
  obtain ⟨D,a,_,ha,hi⟩ := exists_linearIndependent' ℂ (Y ∘ σ)
  have : Finite D := hi.finite
  let _ := Fintype.ofFinite D
  have hs : ⊤ ≤ Submodule.span ℂ (Set.range ((Y ∘ σ) ∘ a)) := by
    have he : Set.range (Y ∘ σ) = Set.range Y := by
      ext y
      exact ⟨fun ⟨i,hi⟩ => ⟨σ i,hi⟩, fun ⟨i,hi⟩ => ⟨σ.symm i,by simp [hi]⟩⟩
    rw [ha, he, hy]
  let B := Basis.mk hi hs
  obtain ⟨L,H,hg,ht,he⟩ := frame_transitions B a X (Y ∘ σ)
    (fun b => (Basis.mk_apply hi hs b).symm) f g h
  obtain ⟨c,hc⟩ := frame_ratios a g H (fun b i => L b (X i))
    (fun b i => B.coord b (Y (σ i))) hg ht he
  obtain ⟨F,hF⟩ := frame_rescaled B a X (Y ∘ σ) L c hc
  exact degenerates_of_scaled σ F c hF

end ATG.Cancellation
