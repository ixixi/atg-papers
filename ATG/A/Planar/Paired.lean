module

public import ATG.A.Planar.Rectangle

/-! Pairing uses the same price as the two moved phases. At the center
a single local matrix contracts the two column legs. -/

@[expose] public section
noncomputable section
namespace ATG.A.Network
open Shape
open scoped Matrix

theorem raw_pair (H : NetworkValue) {I L : Type} [Fintype I] [Fintype L] [DecidableEq I]
    (M N : Matrix L I ℂ) :
    H.val rectShape (pack (fourLeg (Mᵀ * N))) ≤
      H.val (triShape left) (unpack (listTensor M)) * H.val (triShape right) (unpack (listTensor N)) := by
  classical
  let s : Shape (((I × I) × L) × ((I × I) × L)) := triShape left ⊠ₛ triShape right
  let t : Shape (Quad I) := rectShape
  have h₁ : Local s t (fun y x => delta y (x.1.1, x.2.1)) :=
    (local_delta t).pre (s' := s) (t' := t) (fun x => (x.1.1,x.2.1)) id
      (fun _ _ _ h => ⟨h.1.1,h.2.1⟩) (fun _ _ _ h => h)
  have h₂ : Local s t (fun _ x => delta x.1.2 x.2.2) :=
    .single center _ fun _ _ _ _ _ h => by rw [h.1.2 rfl,h.2.2 rfl]
  rw [← H.product]
  refine H.mono _ _ (h₁.mul h₂) ?_
  rintro ⟨⟨i,j⟩,u,v⟩
  simp [Fintype.sum_prod_type,pairArray,unpack,pack,delta,ite_mul,mul_ite,
    Prod.ext_iff,ite_and,contract_lists]

theorem paired (H : NetworkValue) :
    PairingBound (triangle H left) (triangle H right) (rect H) := by
  intro I L _ _ _ M N hm hn
  have hp := raw_pair H M N
  rw [unnormalize _ _ _ hm,unnormalize _ _ _ hn,← Real.rpow_add (by norm_num : (0:ℝ) < 2)] at hp
  have he := Real.rpow_le_rpow (H.nonneg _ _) hp (inv_nonneg.mpr width_bounds.1.le)
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv] at he
  exact he

/-- All planar systems with the given wire and diagonal prices obey
the two-basis bound. No Gaussian formula or symmetry is used. -/
theorem ordinary_excess (H : NetworkValue) (hs : Spectral H) {k : ℕ} (hk : 0 < k) :
    3 / 2 * (k:ℝ) + 1 + excess k ≤
      bits (triangle H left (listTensor (twoBases ℂ k))) := by
  have hf := (triangle_rules H left hs.1).1
  have hg := (triangle_rules H right hs.2.1).1
  exact twoBases_comparison hk hf.1 hf.2.2 hg.1 hg.2.2 (triple_diagonal hg)
    (rectangle_rules (rect_rules H hs)) (paired H) (rect_walsh H k)

end ATG.A.Network
