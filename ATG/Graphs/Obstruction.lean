module

public import ATG.Graphs.Minor

/-! Uniform separation from zero for each law with an obstructing two-by-two submatrix. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {p : I × J → ℝ}
  {f : Evaluation}

theorem tilted_limit {θ : ℝ} (ht : θ ∈ Set.Ico (0:ℝ) 1) :
    Tendsto (fun n : ℕ => tilted (θ^n)) atTop (𝓝 (tilted 0)) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one ht.1 ht.2
  apply tendsto_pi_nhds.mpr
  intro z
  by_cases hz : z = (true,true)
  · simp only [tilted,hz,ite_true]
    exact h.div (h.const_add 3) (by norm_num)
  simp only [tilted,ite_eq_right hz]
  exact (tendsto_const_nhds (x:=(1:ℝ))).div (h.const_add 3) (by norm_num)

theorem tilted_positive {θ : ℝ} (ht : θ ∈ Set.Ico (0:ℝ) 1) :
    ∃ n : ℕ, 0 < n ∧ ∃ b : ℝ, 0 < b ∧ ∀ f : Evaluation, System f →
      b < gain (middle f) Prod.fst Prod.snd (tilted (θ^n)) := by
  obtain ⟨b,hb,hg⟩ := uniform_path_gap
  have h := tilted_limit ht
  have hu := limit_edit h (tendsto_const_nhds (x:=tilted 0))
  rw [edit_zero (tilted_law le_rfl)] at hu
  have hs := (continuous_score Prod.fst Prod.snd).continuousAt.tendsto.comp h
  have he := (hu.add hs).eventually (gt_mem_nhds (show
    0 + score Prod.fst Prod.snd (tilted 0) < b/2 + score Prod.fst Prod.snd (tilted 0) by linarith))
  obtain ⟨n,hn,hv⟩ := ((eventually_gt_atTop (0:ℕ)).and he).exists
  refine ⟨n,hn,b/2,half_pos hb,fun f hf => ?_⟩
  have ht' := typePrice_edit hf.2.1.1 hf.2.1.2 Prod.fst Prod.snd
    (tilted_law (pow_nonneg ht.1 n)) (tilted_law le_rfl)
  have hx := hg f hf
  have hi : Function.Injective (pair (Prod.fst (α:=Bool) (β:=Bool)) Prod.snd) := fun _ _ e => e
  rw [threeGain,← tilted_zero,gain_score _ _ _ hi] at hx
  rw [gain_score _ _ _ hi]
  change editCost (tilted (θ^n)) (tilted 0) + score Prod.fst Prod.snd (tilted (θ^n)) <
    b/2 + score Prod.fst Prod.snd (tilted 0) at hv
  linarith

omit [Fintype I] [Fintype J] in
def Obstruction (p : I × J → ℝ) : Prop :=
  ∃ i k j l, 0 < p (i,j) ∧ 0 < p (i,l) ∧ 0 < p (k,j) ∧
    p (i,j) * p (k,l) < p (i,l) * p (k,j)

theorem law_separation (hp : p ∈ laws (I × J)) (h : Obstruction p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : Evaluation, System f →
      ε < gain (middle f) Prod.fst Prod.snd p := by
  obtain ⟨i,k,j,l,ha,hb,hc,hd⟩ := h
  have hi : i ≠ k := by rintro rfl; linarith
  have hj : j ≠ l := by rintro rfl; linarith
  let θ := p (i,j) * p (k,l) / (p (i,l) * p (k,j))
  have ht : θ ∈ Set.Ico (0:ℝ) 1 :=
    ⟨div_nonneg (mul_nonneg ha.le (hp.1 _)) (by positivity),
      (div_lt_one (by positivity)).mpr hd⟩
  obtain ⟨n,hn,b,h₀,hg⟩ := tilted_positive ht
  let w := commonWeight (p (i,j)) (p (i,l)) (p (k,j))
  have hw : 0 < w := weight_pos ha hb hc
  have hn' : (0:ℝ) < n := by positivity
  have hθ : 0 ≤ θ := ht.1
  refine ⟨(3 + θ^n) * w^n * b / n,by positivity,fun f hf => ?_⟩
  rw [div_lt_iff₀' hn']
  exact (mul_lt_mul_of_pos_left (hg f hf) (by positivity : 0 < (3 + θ^n) * w^n)).trans_le
    (minor_power hf.2 hp (bit_injective hi) (bit_injective hj) ha hb hc (hp.1 (k,l))
      rfl rfl rfl rfl hn)

end ATG.Graphs
