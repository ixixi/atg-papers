module

public import ATG.Cancellation.GhzLiftFrames
public import ATG.Cancellation.GhzDet
public import ATG.Cancellation.GhzRecover

/-! Cancellation on the boundary for catalysts with no proper central projection. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Module Filter
open scoped Topology TensorProduct

variable {I V A B C : Type} [Fintype I] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
  {R : A →ₗ[ℂ] B →ₗ[ℂ] C} {X Y : I → V}

/-- On a concise catalyst this condition concerns the usual left adjoint algebra. -/
theorem centralProj_iff_commute (hR : Concise R) (p : End ℂ A) :
    CentralProj R p ↔ (∃ q, AdjointPair R p q) ∧ p * p = p ∧
      ∀ u v, AdjointPair R u v → Commute p u := by
  have hs (a b : A) (h : ∀ y, R a y = R b y) : a = b := by
    apply sub_eq_zero.mp
    exact hR.1 _ fun y => by simp [h y]
  constructor
  · rintro ⟨hp,hi,hc⟩
    refine ⟨hp,LinearMap.ext fun a => hs _ _ (hi a),fun u v huv => ?_⟩
    exact LinearMap.ext fun a => hs _ _ (fun b => (hc u v huv a b).trans (huv (p a) b).symm)
  · rintro ⟨hp,hi,hc⟩
    refine ⟨hp,fun a b => ?_,fun u v huv a b => ?_⟩
    · change R ((p * p) a) b = _
      rw [hi]
    · change R ((p * u) a) b = _
      rw [(hc u v huv).eq]
      exact huv (p a) b

/-- Contribution of one label in the presence of a catalyst. -/
def mixedColumn (R : A →ₗ[ℂ] B →ₗ[ℂ] C) (i : I) :
    V →ₗ[ℂ] (I → A) →ₗ[ℂ] (I → B) →ₗ[ℂ] (V ⊗[ℂ] C) where
  toFun v := LinearMap.mk₂ ℂ (fun a b => v ⊗ₜ[ℂ] R (a i) (b i))
    (by intros; simp [TensorProduct.tmul_add]) (by intros; simp [TensorProduct.tmul_smul])
    (by intros; simp [TensorProduct.tmul_add]) (by intros; simp [TensorProduct.tmul_smul])
  map_add' := by intros; ext; simp [TensorProduct.add_tmul]
  map_smul' := by intros; ext; simp [TensorProduct.smul_tmul]

theorem mixedColumn_sum (σ : Equiv.Perm I) (Y : I → V) (R : A →ₗ[ℂ] B →ₗ[ℂ] C) :
    (∑ i, mixedColumn R (σ i) (Y (σ i))) = mixed Y R := by
  rw [Equiv.sum_comp σ (fun i => mixedColumn R i (Y i))]
  ext a b
  simp [LinearMap.sum_apply,mixedColumn]

variable [FiniteDimensional ℂ V]

theorem mixed_degenerates_of_labelled (hy : ∀ i, Y i ≠ 0) (R : A →ₗ[ℂ] B →ₗ[ℂ] C)
    (h : Degenerates (labelled X) (labelled Y)) : Degenerates (mixed X R) (mixed Y R) := by
  obtain ⟨σ,f,c,hc⟩ := (labelled_degenerates_iff hy).mp h
  let g : ℕ → Changes (I → A) (I → B) (V ⊗[ℂ] C) := fun n =>
    (LinearMap.pi (fun i => c n i • LinearMap.proj (σ i)),
     LinearMap.pi (fun i => LinearMap.proj (σ i)),TensorProduct.map (f n) LinearMap.id)
  have he (n : ℕ) : imageBy (mixed X R) (g n) =
      ∑ i, mixedColumn R (σ i) (c n i • f n (X i)) := by
    ext a b
    simp [imageBy_apply,g,LinearMap.sum_apply,mixedColumn,map_sum,
      TensorProduct.tmul_smul]
  refine ⟨g,fun l => ?_⟩
  simp_rw [he,← mixedColumn_sum σ Y R,map_sum]
  exact tendsto_finsetSum _ (fun i _ => hc i (l.comp (mixedColumn R (σ i))))

variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] [FiniteDimensional ℂ C]

set_option maxHeartbeats 600000 in
/-- Full local mixing, with a single sequence. Only the target needs to span. -/
theorem mixed_iff_labelled_of_central (hx : Simple X) (hy : Simple Y)
    (hs : Submodule.span ℂ (Set.range Y) = ⊤)
    (hr : R ≠ 0) (hR : Concise R) (hC : ∀ u, CentralProj R u → u = 0 ∨ u = LinearMap.id) :
    Degenerates (mixed X R) (mixed Y R) ↔ Degenerates (labelled X) (labelled Y) := by
  refine ⟨fun h => ?_,mixed_degenerates_of_labelled hy.1 R⟩
  obtain ⟨a,b,hab⟩ : ∃ a b, R a b ≠ 0 := by
    by_contra! hh
    exact hr (LinearMap.ext fun a => LinearMap.ext fun b => hh a b)
  let : Nontrivial A := ⟨a,0,by intro he; simp [he] at hab⟩
  let : Nontrivial C := ⟨R a b,0,hab⟩
  let d := (Module.finBasis ℂ A).equivFun
  let : NormedAddCommGroup A := NormedAddCommGroup.induced A _ d d.injective
  let : NormedSpace ℂ A := NormedSpace.induced ℂ A _ d
  let e := (Module.finBasis ℂ B).equivFun
  let : NormedAddCommGroup B := NormedAddCommGroup.induced B _ e e.injective
  let : NormedSpace ℂ B := NormedSpace.induced ℂ B _ e
  obtain ⟨σ,f,g,hg⟩ := Moving.frames hx hy hR hC h
  exact labelled_of_frames hs σ f g hg

end ATG.Cancellation
