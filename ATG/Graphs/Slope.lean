module

public import ATG.Graphs.Arc
public import ATG.Graphs.Interpolation

/-! Interpolation in one row after choosing a chart for a finite list. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {m n : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I] {f : Evaluation}

def slope (ξ : I → ℂ) : Matrix Bool I ℂ := Matrix.of fun b i => if b then ξ i else 1

theorem chart (hf : LocalRules f) (X : Matrix (ZMod 2) I ℂ) :
    ∃ ξ : I → ℂ, f (listTensor X) ≤ f (listTensor (slope ξ)) := by
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset (univ.image fun i => - X 0 i / X 1 i)
  let w := fun i => X 0 i + t * X 1 i
  let ξ := fun i => X 1 i / w i
  have hξ (i : I) : w i * ξ i = X 1 i := by
    by_cases h : w i = 0
    · have he : X 1 i = 0 := by
        by_contra hh
        apply ht
        exact mem_image.mpr ⟨i,mem_univ i,((eq_div_iff hh).mpr (by unfold w at h; linear_combination h)).symm⟩
      rw [h,zero_mul,he]
    exact mul_div_cancel₀ _ h
  let V : ZMod 2 → Bool → ℂ := fun x b =>
    if x = 0 then (if b then -t else 1) else (if b then 1 else 0)
  have hh : localImage (fun i j => w i * delta i j) delta V (listTensor (slope ξ)) =
      listTensor X := by
    funext i j k
    by_cases he : i=j
    · subst j
      rcases (show ∀ x : ZMod 2, x=0 ∨ x=1 by decide) k with rfl|rfl
      · simp [localImage,delta,listTensor,V,slope]
        have hw : w i = X 0 i + t*X 1 i := rfl
        linear_combination -t * hξ i + hw
      · simpa [localImage,delta,listTensor,V,slope,Fintype.sum_bool] using hξ i
    simp [localImage,delta,listTensor,he]
  exact ⟨ξ,hh ▸ hf.1 _ _ _ _⟩

theorem interpolate_slope (hm : n < m) (ξ : I → ℂ) :
    ∃ W : (I → ZMod m) → ℂ,
      coordinates n (listTensor (slope ξ)) =
        ∑ a, W a • coordinates n (listTensor (sampleList (bitStep m) a)) := by
  let e := fun i : Fin (n+1) => (i.val : ZMod m)
  have he : Function.Injective e := fun i j h =>
    Fin.ext ((cast_under (N:=m) (by omega : i.val<m) (by omega : j.val<m)).mp h)
  have hw (i : I) := interpolation _ he (fun c => ξ i ^ c.val)
  choose w hw using hw
  have he' (i : I) (c : Bool → Fin (n+1)) :
      ∏ j, slope ξ j i ^ (c j).val =
        ∑ v, w i v * ∏ j, phase (v * bitStep m j) ^ (c j).val := by
    simp_rw [← phase_mul_sum]
    simpa [slope,Fintype.prod_bool,frequency,bitStep,Fintype.sum_bool,e] using (hw i (c true)).symm
  refine ⟨fun a => ∏ i, w i (a i), ?_⟩
  funext x y z
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
  simp only [← wordList_tensor, Pi.smul_apply, smul_eq_mul, listTensor]
  by_cases h : x = y
  · subst y
    simp only [ite_true, group_word]
    simp_rw [he']
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro a _
    simp only [prod_mul_distrib, sampleList, Matrix.of_apply]
  simp [h]

theorem slope_bound [Nonempty I] (hf : LocalRules f) (hp : Multiplicative f)
    (hm : n<m)
    (ξ : I → ℂ) (hx : 0 < f (listTensor (slope ξ))) :
    ∃ a : I → ZMod m,
      n * bits (f (listTensor (slope ξ))) ≤
        (3/2:ℝ) * Fintype.card I * logb 2 m + n * bits (f (listTensor (sampleList (bitStep m) a))) := by
  obtain ⟨w,hw⟩ := interpolate_slope hm ξ
  obtain ⟨a, -, ha⟩ := exists_max_image univ
    (fun a : I → ZMod m => f (listTensor (sampleList (bitStep m) a))) univ_nonempty
  refine ⟨a,?_⟩
  have ht : f (listTensor (slope ξ)) ^ n ≤
      (m:ℝ) ^ Fintype.card I * f (listTensor (sampleList (bitStep m) a)) ^ n := by
    rw [← power_value hf hp, hw]
    apply (price_sum_le hf.1 hf.2.1 hf.2.2 _ _).trans
    calc
      _ ≤ ∑ _b : I → ZMod m, f (listTensor (sampleList (bitStep m) a)) ^ n := by
        apply sum_le_sum
        intro b hb
        by_cases e : w b = 0
        · rw [e, zero_smul, zero_price hf.1 hf.2.2]
          exact (pow_pos (phase_positive hf (bitStep m) a) _).le
        rw [scale_eq hf.1 _ e, power_value hf hp]
        exact pow_le_pow_left₀ (phase_positive hf (bitStep m) b).le (ha _ hb) _
      _ = _ := by simp [ZMod.card]
  have hh := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (pow_pos hx n) ht
  have hm : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hy := phase_positive hf (bitStep m) a
  rw [logb_mul (by positivity) (by positivity), logb_pow, logb_pow, logb_pow] at hh
  unfold bits
  linarith

end ATG.Graphs
