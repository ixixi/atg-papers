module

public import ATG.Graphs.PathNumber
public import ATG.Graphs.Individual

/-! The path lower bound, balanced bit limit and full two-sided estimate for a finite auxiliary. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {f : Evaluation}

theorem alpha_path (hf : Both f) : 3 * threeGain f (1/3) (1/3) ≤ alpha f := by
  have ht := three_upper hf (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num : (0:ℝ) ≤ 1/3)
    (by norm_num)
  norm_num at ht
  linarith only [ht]

theorem uniform_from_path :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : Evaluation, System f → δ < alpha (middle f) := by
  obtain ⟨b,hb,h⟩ := uniform_path_gap
  exact ⟨3*b,by positivity,fun f hf =>
    (mul_lt_mul_of_pos_left (h f hf) (by norm_num : (0:ℝ)<3)).trans_le (alpha_path hf.2)⟩

theorem coefficient_strict (hf : System f) :
    0 ≤ coefficient (middle f) ∧ coefficient (middle f) < 1/2 :=
  ⟨(coefficient_bounds hf.2).1,sub_lt_self _ (alpha_positive hf)⟩

theorem cycle_ratio (hf : System f) :
    1/4300 < cycleGain (middle f) 4096 / (11*log 2) ∧
    cycleGain (middle f) 4096 / (11*log 2) ≤ alpha (middle f) := by
  have h := cycle_alpha hf 4096 (by norm_num)
  have he : log ((4096:ℕ):ℝ) = 12 * log 2 := by
    rw [show (4096:ℕ) = 2^12 by norm_num,Nat.cast_pow,log_pow]
    norm_num
  have hp : 0 < 11 * log 2 := by linarith [log_two_gt_d9]
  rw [he] at h
  rw [lt_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · linarith only [(cycle_number hf).1,log_two_gt_d9]
  linarith only [h]

variable {A I J W : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype W]
  {w : W → ℝ} {q : W → A → ℝ} {p : A → ℝ}

theorem auxiliary_interval (hf : Both f) (x : A → I) (y : A → J)
    (hw : w ∈ laws W) (hq : ∀ i, q i ∈ laws A) (hp : p = ∑ i, w i • q i) :
    let a := disclosureInfo w q (pair x y) p - disclosureInfo w q x p
    let b := disclosureInfo w q (pair x y) p - disclosureInfo w q y p
    let d := gain f x y p - ∑ i, w i * gain f x y (q i)
    (-(min a b)/2 ≤ d) ∧ d ≤ (a+b)/2 ∧
      gain f x y p ≤ alpha f * (∑ i, w i * information x y (q i)) + (a+b)/2 := by
  intro a b d
  have hl := mixture_lower hf.1.1 hf.1.2 x y hw hq hp
  have hr := mixture_lower hf.2.1 hf.2.2 y x hw hq hp
  have he : disclosureInfo w q (pair y x) p = disclosureInfo w q (pair x y) p := by
    have ht (p : A → ℝ) : entropy (marginal (pair y x) p) =
        entropy (marginal (pair x y) p) := observe_congr p (fun _ _ => by simp [pair,and_comm])
    simp only [disclosureInfo,ht]
  simp only [gain_reverse,he] at hr
  refine ⟨?_,?_,?_⟩
  · rcases min_choice a b with h|h
    · rw [h]
      exact hl
    rw [h]
    exact hr
  · unfold d a b
    linarith only [mixture_upper hf.1.1 hf.1.2 x y hw hq hp]
  unfold a b
  linarith only [auxiliary_bound hf x y hw hq hp]

theorem auxiliary_variable (hf : Both f) (x : A → I) (y : A → J)
    (c : A → W) (hp : p ∈ laws A) (h : ∀ i, 0 < marginal c p i) :
    let w := marginal c p
    let q := branch c p
    let a := disclosureInfo w q (pair x y) p - disclosureInfo w q x p
    let b := disclosureInfo w q (pair x y) p - disclosureInfo w q y p
    let d := gain f x y p - ∑ i, w i * gain f x y (q i)
    (-(min a b)/2 ≤ d) ∧ d ≤ (a+b)/2 ∧
      gain f x y p ≤ alpha f * (∑ i, w i * information x y (q i)) + (a+b)/2 :=
  auxiliary_interval hf x y (marginal_mem c hp) (fun i => branch_law hp c i (h i))
    (branch_sum c h)

end ATG.Graphs
