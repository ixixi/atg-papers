module

public import ATG.A.Planar.Phase

/-! The two-phase weighted swap, specialized to the elementary abelian
two-group. Four Walsh transforms and two pairings are all local. -/

@[expose] public section
noncomputable section
namespace ATG.A.Network

open Shape Finset
variable {k : ℕ}
local notation "W" => walsh ℂ k
local notation "n" => ((2:ℂ)^k)

theorem unit_walsh (x y : Word k) : W x y ≠ 0 := by
  simp [walsh]
  split <;> norm_num

theorem contraction (x y u v : Word k) :
    (∑ i, ∑ j, ∑ l, ∑ m,
      (W x i * W y j * W i l * W j m * W u l * W v m * (n^3)⁻¹) * (W i j * W l m)) =
      if x = v ∧ y = u then W x y else 0 := by
  have hm (i j l : Word k) :
      (∑ m, (W x i * W y j * W i l * W j m * W u l * W v m * (n^3)⁻¹) * (W i j * W l m)) =
        (W x i * W y j * W i l * W u l * (n^3)⁻¹ * W i j) *
          (if j + v = l then n else 0) := by
    simp only [← word_cancel (j+v) l, ← walsh_sum ℂ, mul_sum]
    refine sum_congr rfl (fun m _ => ?_)
    rw [walsh_add,walsh_add]
    ring
  simp_rw [hm, mul_ite, mul_zero, Fintype.sum_ite_eq]
  have hj (i j : Word k) :
      W x i * W y j * W i (j + v) * W u (j + v) * (n^3)⁻¹ * W i j * n =
        W (x + v) i * W (y + u) j * W u v * (n^3)⁻¹ * n := by
    have hs : W j i * W j i = 1 := by
      rw [← walsh_add, (word_cancel j j).mpr rfl]
      simp [walsh]
    rw [walsh_comm ℂ i (j+v),walsh_comm ℂ u (j+v),walsh_comm ℂ i j,
      walsh_add,walsh_add,walsh_add,walsh_add,walsh_comm ℂ j u,walsh_comm ℂ v u]
    linear_combination W x i * W y j * W v i * W u j * W u v * (n^3)⁻¹ * n * hs
  simp_rw [hj]
  simp only [← sum_mul, ← mul_sum, walsh_sum, word_cancel]
  by_cases hx : x = v
  · subst v
    by_cases hy : y = u
    · subst u
      simp only [ite_true, and_self, walsh_comm ℂ y x]
      field_simp
    simp [hy]
  simp [hx]

def swapMap (k : ℕ) (y : Quad (Word k)) (z : Quad (Word k) × Quad (Word k)) : ℂ :=
  (walsh ℂ k) y.1.1 z.1.1.1 * (walsh ℂ k) y.2.1 z.1.2.1 *
  (walsh ℂ k) z.1.1.2 z.2.1.1 * (walsh ℂ k) z.1.2.2 z.2.2.1 *
  (walsh ℂ k) y.2.2 z.2.1.2 * (walsh ℂ k) y.1.2 z.2.2.2 * (((2:ℂ)^k)^3)⁻¹

theorem local_swap (k : ℕ) (p r a b u v : Point) :
    Local (corners p a r b ⊠ₛ corners a u b v) (corners p v r u) (swapMap k) := by
  unfold swapMap
  refine .mul (.mul (.mul (.mul (.mul (.mul ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact .single p _ fun _ _ _ _ hy hz => by rw [hy.1.1 rfl,hz.1.1.1 rfl]
  · exact .single r _ fun _ _ _ _ hy hz => by rw [hy.2.1 rfl,hz.1.2.1 rfl]
  · exact .single a _ fun _ _ _ _ _ hz => by rw [hz.1.1.2 rfl,hz.2.1.1 rfl]
  · exact .single b _ fun _ _ _ _ _ hz => by rw [hz.1.2.2 rfl,hz.2.2.1 rfl]
  · exact .single u _ fun _ _ _ _ hy hz => by rw [hy.2.2 rfl,hz.2.1.2 rfl]
  · exact .single v _ fun _ _ _ _ hy hz => by rw [hy.1.2 rfl,hz.2.2.2 rfl]
  · exact .single p _ fun _ _ _ _ _ _ => rfl

theorem swapped (k : ℕ) (y : Quad (Word k)) :
    phase (walsh ℂ k) y = ∑ z, swapMap k y z * pairArray (phase (walsh ℂ k)) (phase (walsh ℂ k)) z := by
  rcases y with ⟨⟨x,v⟩,y,u⟩
  simp only [phase,swapMap,pairArray,Fintype.sum_prod_type]
  rw [← contraction]
  symm
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · refine sum_congr rfl fun j _ => ?_
    rw [sum_eq_single j]
    · refine sum_congr rfl fun l _ => ?_
      rw [sum_eq_single l]
      · refine sum_congr rfl fun m _ => ?_
        rw [sum_eq_single m]
        · simp
        · intros z _ hz
          simp [Ne.symm hz]
        · simp
      · intros z _ hz
        simp [Ne.symm hz]
      · simp
    · intros z _ hz
      simp [Ne.symm hz]
    · simp
  · intros z _ hz
    simp [Ne.symm hz]
  · simp

theorem swap_bound (H : NetworkValue) (k : ℕ) (p r a b u v : Point) :
    charge H (walsh ℂ k) p v r u ≤ charge H (walsh ℂ k) p a r b * charge H (walsh ℂ k) a u b v := by
  unfold charge
  rw [← H.product]
  exact H.mono _ _ (local_swap k p r a b u v) (swapped k)

end ATG.A.Network
