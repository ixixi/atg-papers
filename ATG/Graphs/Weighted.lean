module

public import ATG.Graphs.Necessary

/-! Gain of a finite measure. Zero-mass branches have zero weight
and may use the original law in a convex combination. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
  {f : Evaluation} {w : A → ℝ} {x : A → I} {y : A → J}

def total (w : A → ℝ) := ∑ a, w a

def normalized (w : A → ℝ) (a : A) := w a / total w

def weightedGain (f : Evaluation) (x : A → I) (y : A → J) (w : A → ℝ) :=
  total w * gain f x y (normalized w)

theorem total_nonneg (hw : ∀ a, 0 ≤ w a) : 0 ≤ total w :=
  sum_nonneg fun a _ => hw a

theorem total_zero (hw : ∀ a, 0 ≤ w a) (h : total w = 0) (a : A) : w a = 0 :=
  le_antisymm ((single_le_sum (s:=univ) (f:=w) (fun i _ => hw i) (mem_univ a)).trans h.le) (hw a)

theorem normalized_law (hw : ∀ a, 0 ≤ w a) (h : 0 < total w) : normalized w ∈ laws A := by
  exact ⟨fun a => div_nonneg (hw a) h.le,by simp only [normalized,← sum_div]; exact div_self h.ne'⟩

theorem weighted_nonneg (hf : Both f) (x : A → I) (y : A → J) (hw : ∀ a, 0 ≤ w a) :
    0 ≤ weightedGain f x y w := by
  rw [weightedGain]
  rcases (total_nonneg hw).eq_or_lt with h|h
  · rw [← h,zero_mul]
  exact mul_nonneg h.le (gain_nonneg hf x y (normalized_law hw h))

theorem weighted_reverse (f : Evaluation) (x : A → I) (y : A → J) (w : A → ℝ) :
    weightedGain (reverseSites f) y x w = weightedGain f x y w := by
  rw [weightedGain,weightedGain,gain_reverse]

omit [Fintype I] in
theorem marginal_factor (x : A → I) (w : A → ℝ) (k : I → ℝ) (i : I) :
    marginal x (fun a => k (x a) * w a) i = k i * marginal x w i := by
  rw [marginal,marginal,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : x a = i <;> simp [h]

omit [Fintype I] in
theorem marginal_normalized (x : A → I) (w : A → ℝ) (i : I) :
    marginal x (normalized w) i = marginal x w i / total w := by
  rw [marginal,marginal,sum_div]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : x a = i <;> simp [h,normalized]

omit [Fintype I] [Fintype J] in
theorem weighted_channel (x : A → I) (y : A → J) (hw : ∀ a, 0 ≤ w a) (k : I → ℝ)
    (hk : ∀ i, 0 ≤ k i) (h : 0 < total (fun a => k (x a) * w a)) :
    normalized (fun a => k (x a) * w a) ∈ channelLaws x y
      (fun i j => marginal (pair x y) w (i,j) / marginal x w i) := by
  refine ⟨normalized_law (fun a => mul_nonneg (hk _) (hw a)) h,fun i j => ?_⟩
  rw [marginal_normalized,marginal_normalized,marginal_factor x]
  have he := marginal_factor (pair x y) w (k ∘ Prod.fst) (i,j)
  change marginal (pair x y) (fun a => k (x a) * w a) (i,j) =
    k i * marginal (pair x y) w (i,j) at he
  rw [he]
  by_cases hz : marginal x w i = 0
  · have hh : marginal (pair x y) w (i,j) = 0 := by
      apply le_antisymm _ (sum_nonneg fun a _ => by split; exact hw a; exact le_rfl)
      apply le_trans _ hz.le
      apply sum_le_sum
      intro a _
      by_cases h : pair x y a = (i,j)
      · simp [h,show x a = i from congrArg Prod.fst h]
      simp [h]
      split <;> [exact hw a; exact le_rfl]
    rw [hh,hz]
    simp
  field_simp


theorem weighted_disclose {T : Type} [Fintype T] {d : T → ℝ} {k : T → I → ℝ} {s : ℝ}
    (hf : LocalRules f) (hm : Multiplicative f) (x : A → I) (y : A → J) (hw : ∀ a, 0 ≤ w a)
    (hd : ∀ t, 0 ≤ d t) (hk : ∀ t i, 0 ≤ k t i) (hs : 0 < s) (he : ∀ i, ∑ t, d t * k t i = s) :
    ∑ t, d t * weightedGain f x y (fun a => k t (x a) * w a) ≤ s * weightedGain f x y w := by
  let v (t : T) (a : A) := k t (x a) * w a
  have hv (t a) : 0 ≤ v t a := mul_nonneg (hk _ _) (hw _)
  rcases (total_nonneg hw).eq_or_lt with h|h
  · have ht (t : T) : total (v t) = 0 := by simp [total,v,total_zero hw h.symm]
    change ∑ t, d t * weightedGain f x y (v t) ≤ _
    simp only [weightedGain,ht,← h,zero_mul,mul_zero,sum_const_zero,le_refl]
  let b (t : T) := d t * total (v t) / (s * total w)
  let u (t : T) := if 0 < total (v t) then normalized (v t) else normalized w
  have hdv (a : A) : ∑ t, d t * v t a = s * w a := by
    simp [v,← mul_assoc,← sum_mul,he]
  have hb : b ∈ laws T := by
    refine ⟨fun t => div_nonneg (mul_nonneg (hd t) (total_nonneg (hv t))) (by positivity),?_⟩
    simp only [b,← sum_div]
    rw [div_eq_iff (by positivity),one_mul]
    simp only [total,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => hdv a
  have hu (t : T) : u t ∈ channelLaws x y
      (fun i j => marginal (pair x y) w (i,j) / marginal x w i) := by
    dsimp [u]
    split
    · exact weighted_channel x y hw (k t) (hk t) ‹_›
    simpa using weighted_channel x y hw (fun _ => 1) (fun _ => zero_le_one)
      (by simpa using h)
  have hbu (t : T) (a : A) : b t * u t a = d t * v t a / (s * total w) := by
    dsimp [u,b]
    split
    · unfold normalized
      field_simp
    have hz := le_antisymm (le_of_not_gt ‹_›) (total_nonneg (hv t))
    simp [hz,total_zero (hv t) hz]
  have hq : ∑ t, b t • u t = normalized w := by
    funext a
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hbu,← sum_div,hdv,normalized]
    field_simp
  have hh := disclosure hf hm hb hu
  rw [hq] at hh
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (mul_pos hs h).le) |>.trans_eq
    (show s * total w * gain f x y (normalized w) = s * weightedGain f x y w by
      rw [weightedGain,mul_assoc])
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  change d t * weightedGain f x y (v t) ≤ _
  simp only [b,u,weightedGain]
  split
  · exact le_of_eq (by field_simp)
  have hz := le_antisymm (le_of_not_gt ‹_›) (total_nonneg (hv t))
  simp [hz]


end ATG.Graphs
