module

public import ATG.Cancellation.GhzWeak

/-! A target column basis gives a moving frame, an actual source basis and exact
transition equations for all the remaining columns. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Filter Module
open scoped TensorProduct Topology

variable {I D V C : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup C] [Module ℂ C]

def frameCoord (l : Dual ℂ V) : V ⊗[ℂ] C →ₗ[ℂ] C :=
  (TensorProduct.lid ℂ C).toLinearMap.comp (TensorProduct.map l LinearMap.id)

@[simp] theorem frameCoord_tmul (l : Dual ℂ V) (x : V) (c : C) :
    frameCoord l (x ⊗ₜ[ℂ] c) = l x • c := by
  simp [frameCoord]

variable [Fintype D]

def frameMap (B : Basis D ℂ V) (P : D → V) (G : D → End ℂ C) : End ℂ (V ⊗[ℂ] C) :=
  ∑ b, (TensorProduct.mk ℂ V C (P b)).comp ((G b).comp (frameCoord (B.coord b)))

theorem frameMap_apply (B : Basis D ℂ V) (P : D → V) (G : D → End ℂ C)
    (z : V ⊗[ℂ] C) :
    frameMap B P G z = ∑ b, P b ⊗ₜ[ℂ] G b (frameCoord (B.coord b) z) := by
  simp [frameMap, LinearMap.sum_apply]

theorem frameMap_id (B : Basis D ℂ V) :
    frameMap B B (fun _ => (LinearMap.id : End ℂ C)) = LinearMap.id := by
  apply TensorProduct.ext'
  intro x c
  simp only [frameMap_apply, frameCoord_tmul, LinearMap.id_apply, Basis.coord_apply,
    ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, Basis.sum_repr]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ C]

theorem frameMap_limit (B : Basis D ℂ V) (P : D → V)
    (f : ℕ → End ℂ (V ⊗[ℂ] C)) (g : ℕ → D → End ℂ C)
    (h : ∀ b c, FrameLimit (fun n => f n (P b ⊗ₜ[ℂ] g n b c)) (B b ⊗ₜ[ℂ] c)) :
    FrameLimit (fun n => (f n).comp (frameMap B P (g n))) LinearMap.id := by
  apply FrameLimit.pointwise
  intro z l
  rw [← frameMap_id B]
  simp only [LinearMap.comp_apply, frameMap_apply, map_sum, LinearMap.id_apply]
  exact tendsto_finsetSum _ fun b _ => h b _ l

variable [Nontrivial C]

omit [FiniteDimensional ℂ C] in
theorem frameMap_dual (B : Basis D ℂ V) (P : D → V) (G : D → End ℂ C)
    (hs : Function.Surjective (frameMap B P G)) :
    ∃ L : D → Dual ℂ V, ∀ b j, L b (P j) = B.coord b (B j) := by
  let T := B.constr ℂ P
  obtain ⟨c,hc⟩ := exists_ne (0 : C)
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ hc
  have ht : Function.Surjective T := by
    intro x
    obtain ⟨z,hz⟩ := hs (x ⊗ₜ[ℂ] c)
    refine ⟨∑ b, l (G b (frameCoord (B.coord b) z)) • B b, ?_⟩
    have h := congrArg (contractRight l) hz
    simpa only [frameMap_apply, map_sum, contractRight_tmul, hl, one_smul, T,
      map_smul, Basis.constr_basis] using h
  let e := LinearEquiv.ofBijective T ⟨LinearMap.injective_iff_surjective.mpr ht, ht⟩
  refine ⟨fun b => (B.coord b).comp e.symm.toLinearMap, fun b j => ?_⟩
  have he : e (B j) = P j := B.constr_basis ℂ P j
  simp [← he]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ C] [Nontrivial C] in
theorem frameMap_coord (B : Basis D ℂ V) (P : D → V) (G : D → End ℂ C)
    (L : D → Dual ℂ V) (hl : ∀ b j, L b (P j) = B.coord b (B j))
    (b : D) (z : V ⊗[ℂ] C) :
    frameCoord (L b) (frameMap B P G z) = G b (frameCoord (B.coord b) z) := by
  classical
  rw [frameMap_apply, map_sum, Finset.sum_eq_single b]
  · simp [hl]
  · intro j _ hj
    simp [hl, hj]
  · simp

omit [FiniteDimensional ℂ C] in
theorem frameMap_nonzero (B : Basis D ℂ V) (P : D → V) (G : D → End ℂ C)
    (hs : Function.Surjective (frameMap B P G)) (b : D) : G b ≠ 0 := by
  obtain ⟨L,hl⟩ := frameMap_dual B P G hs
  obtain ⟨c,hc⟩ := exists_ne (0 : C)
  obtain ⟨z,hz⟩ := hs (P b ⊗ₜ[ℂ] c)
  intro h
  have he := frameMap_coord B P G L hl b z
  rw [hz, frameCoord_tmul, hl, h] at he
  exact hc (by simpa using he)

/-- After correcting the basis columns, the block transition equations hold exactly. -/
theorem frame_transitions (B : Basis D ℂ V) (a : D → I) (X Y : I → V)
    (ha : ∀ b, Y (a b) = B b) (f : ℕ → End ℂ (V ⊗[ℂ] C)) (g : ℕ → I → End ℂ C)
    (h : ∀ i c, FrameLimit (fun n => f n (X i ⊗ₜ[ℂ] g n i c)) (Y i ⊗ₜ[ℂ] c)) :
    ∃ (L : D → Dual ℂ V) (H : ℕ → D → I → End ℂ C),
      (∀ᶠ n in atTop, ∀ b, g n (a b) ≠ 0) ∧
      (∀ b i, FrameLimit (fun n => H n b i) (B.coord b (Y i) • LinearMap.id)) ∧
      ∀ᶠ n in atTop, ∀ b i, (g n (a b)).comp (H n b i) = L b (X i) • g n i := by
  let M (n : ℕ) := frameMap B (X ∘ a) (g n ∘ a)
  have hm : FrameLimit (fun n => (f n).comp (M n)) LinearMap.id :=
    frameMap_limit B (X ∘ a) f (fun n => g n ∘ a) fun b c => ha b ▸ h (a b) c
  obtain ⟨u,hu,he⟩ := FrameLimit.correction _ hm
  let F (n : ℕ) := (u n).comp (f n)
  have hi : ∀ᶠ n in atTop, Function.LeftInverse (F n) (M n) := by
    filter_upwards [he] with n hn z
    exact DFunLike.congr_fun hn z
  have hs : ∀ᶠ n in atTop, Function.Surjective (M n) :=
    hi.mono fun _ hn => LinearMap.surjective_of_injective hn.injective
  obtain ⟨m,hm⟩ := hs.exists
  obtain ⟨L,hl⟩ := frameMap_dual B (X ∘ a) (g m ∘ a) hm
  let H (n : ℕ) (b : D) (i : I) := (frameCoord (B.coord b)).comp ((F n).comp
    ((TensorProduct.mk ℂ V C (X i)).comp (g n i)))
  refine ⟨L, H, hs.mono (fun n hn => frameMap_nonzero B (X ∘ a) (g n ∘ a) hn), ?_, ?_⟩
  · intro b i
    apply FrameLimit.pointwise
    intro c
    have ht := (hu.eval (h i c)).map (frameCoord (B.coord b))
    rw [LinearMap.id_apply, frameCoord_tmul] at ht
    exact ht
  · filter_upwards [hi, hs] with n hn sn b i
    ext c
    let z := X i ⊗ₜ[ℂ] g n i c
    have hz : M n (F n z) = z := by
      obtain ⟨x,hx⟩ := sn z
      rw [← hx, hn x]
    have hp := frameMap_coord B (X ∘ a) (g n ∘ a) L hl b (F n z)
    change frameCoord (L b) (M n (F n z)) = _ at hp
    rw [hz] at hp
    exact hp.symm.trans (frameCoord_tmul _ _ _)

end ATG.Cancellation
