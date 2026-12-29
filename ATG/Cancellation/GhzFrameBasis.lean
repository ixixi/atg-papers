module

public import ATG.Cancellation.GhzRecover

/-! The basis and invertibility assertions for the moving frames. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Filter Module
open scoped TensorProduct Topology

variable {D V C : Type} [Fintype D] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup C] [Module ℂ C]

theorem frameMap_basis [FiniteDimensional ℂ V] [Nontrivial C]
    (B : Basis D ℂ V) (P : D → V) (G : D → End ℂ C)
    (hs : Function.Surjective (frameMap B P G)) : ∃ A : Basis D ℂ V, ∀ b, A b = P b := by
  obtain ⟨L,hl⟩ := frameMap_dual B P G hs
  let T := B.constr ℂ P
  have hi : Function.Injective T := by
    intro x y h
    apply B.repr.injective
    ext b
    have he : (L b).comp T = B.coord b := by
      apply B.ext
      intro j
      rw [LinearMap.comp_apply, show T (B j) = P j from B.constr_basis ℂ P j, hl]
    exact DFunLike.congr_fun he.symm _ |>.trans
      ((congrArg (L b) h).trans (DFunLike.congr_fun he _))
  let e := LinearEquiv.ofBijective T ⟨hi, LinearMap.surjective_of_injective hi⟩
  refine ⟨B.map e,fun b => ?_⟩
  rw [Basis.map_apply]
  exact B.constr_basis ℂ P b

theorem frameMap_bijective_blocks [FiniteDimensional ℂ V] [FiniteDimensional ℂ C] [Nontrivial C]
    (B : Basis D ℂ V) (P : D → V) (G : D → End ℂ C)
    (hs : Function.Surjective (frameMap B P G)) (b : D) : Function.Bijective (G b) := by
  obtain ⟨L,hl⟩ := frameMap_dual B P G hs
  have h : Function.Surjective (G b) := by
    intro c
    obtain ⟨z,hz⟩ := hs (P b ⊗ₜ[ℂ] c)
    refine ⟨frameCoord (B.coord b) z,?_⟩
    rw [← frameMap_coord B P G L hl b, hz, frameCoord_tmul, hl]
    simp
  exact ⟨LinearMap.injective_iff_surjective.mpr h,h⟩

theorem frameMap_eventually [FiniteDimensional ℂ V] [FiniteDimensional ℂ C] [Nontrivial C]
    (B : Basis D ℂ V) (P : D → V) (f : ℕ → End ℂ (V ⊗[ℂ] C)) (g : ℕ → D → End ℂ C)
    (h : ∀ b c, FrameLimit (fun n => f n (P b ⊗ₜ[ℂ] g n b c)) (B b ⊗ₜ[ℂ] c)) :
    (∃ A : Basis D ℂ V, ∀ b, A b = P b) ∧
      ∃ u : ℕ → End ℂ (V ⊗[ℂ] C), FrameLimit u LinearMap.id ∧ ∀ᶠ n in atTop,
        Function.Bijective (f n) ∧ Function.Bijective (frameMap B P (g n)) ∧
        (∀ b, Function.Bijective (g n b)) ∧
        Function.LeftInverse (u n) ((f n).comp (frameMap B P (g n))) ∧
        Function.RightInverse (u n) ((f n).comp (frameMap B P (g n))) ∧
        Function.LeftInverse ((u n).comp (f n)) (frameMap B P (g n)) ∧
        Function.RightInverse ((u n).comp (f n)) (frameMap B P (g n)) := by
  obtain ⟨u,hu,he⟩ := FrameLimit.correction _ (frameMap_limit B P f g h)
  have hi : ∀ᶠ n in atTop,
      Function.LeftInverse (u n) ((f n).comp (frameMap B P (g n))) :=
    he.mono fun _ hn x => DFunLike.congr_fun hn x
  obtain ⟨m,hm⟩ := hi.exists
  have hL : Function.LeftInverse ((u m).comp (f m)) (frameMap B P (g m)) := hm
  refine ⟨frameMap_basis B P (g m) (LinearMap.surjective_of_injective hL.injective),
    u,hu,?_⟩
  filter_upwards [hi] with n hn
  have sur := LinearMap.surjective_of_injective hn.injective
  have hF : Function.Surjective (f n) := fun z => by
    obtain ⟨x,hx⟩ := sur z
    exact ⟨frameMap B P (g n) x,hx⟩
  have left : Function.LeftInverse ((u n).comp (f n)) (frameMap B P (g n)) := hn
  have hM := LinearMap.surjective_of_injective left.injective
  refine ⟨⟨LinearMap.injective_iff_surjective.mpr hF,hF⟩,⟨left.injective,hM⟩,
    frameMap_bijective_blocks B P (g n) hM,hn,?_,left,?_⟩
  · intro z
    obtain ⟨x,rfl⟩ := sur z
    rw [hn x]
  · intro z
    obtain ⟨x,rfl⟩ := hM z
    rw [left x]

/-- The map used in the last rescaling step sends the source basis to the
reciprocally scaled target basis. -/
theorem frame_scale_basis (B : Basis D ℂ V) (P : D → V)
    (L : D → Dual ℂ V) (hl : ∀ b j, L b (P j) = B.coord b (B j)) (d : D → ℂ) (j : D) :
    (∑ b, (L b).smulRight ((d b)⁻¹ • B b)) (P j) = (d j)⁻¹ • B j := by
  classical
  rw [LinearMap.sum_apply,Finset.sum_eq_single j]
  · simp [hl]
  · intro b _ hb
    simp [hl,Ne.symm hb]
  · simp


omit [Fintype D] in
theorem frame_denominator (g : ℕ → D → End ℂ C) (w : ℕ → D → ℂ)
    (z : D → End ℂ C) (l : Dual ℂ (End ℂ C))
    (h : ∀ b, FrameLimit (fun n => w n b • g n b) (z b)) (hl : ∀ b, l (z b) ≠ 0) (b : D) :
    ∀ᶠ n in atTop, l (g n b) ≠ 0 := by
  filter_upwards [(h b l).eventually_ne (hl b)] with n hn hz
  exact hn (by rw [map_smul,hz,smul_zero])

end ATG.Cancellation
