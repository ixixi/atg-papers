module

public import ATG.Graphs.Cover

/-! A sharp reverse restriction inequality for homogeneous edge
observations. Passing to powers removes the cost of covering. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {G I J D : Type} [Group G] [Fintype G] [Fintype D] [Nonempty D]
  [Fintype I] [Fintype J] {f : Evaluation}

theorem log_affine_limit {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => log (n*x+1) / n) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x:=log (x+1))).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht := log_error_limit.add h
  rw [add_zero] at ht
  apply squeeze_zero' _ _ ht
  · exact Eventually.of_forall fun n => div_nonneg (log_nonneg (by simp; positivity)) (by positivity)
  filter_upwards with n
  rw [← add_div,← log_mul (by positivity) (by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply log_le_log (by positivity)
  nlinarith

omit [Fintype I] [Fintype G] in
theorem observed_homogeneous (T : Type) {l : G → I} (hl : Homogeneous l) :
    Homogeneous (observed T l) := by
  intro g a b h
  exact funext fun i => hl (g i) (a i) (b i) (congrFun h i)

theorem fee_translate_power (hf : LocalRules f) (hm : Multiplicative f)
    {l : G → I} {r : G → J} (hl : Homogeneous l) (hr : Homogeneous r)
    (p : D → G) (s : Finset G) (hs : s.Nonempty)
    (he : ∀ g ∈ s, ∃ d, l g = l (p d) ∧ r g = r (p d)) (n : ℕ) :
    n * fee f l r ≤ n * fee f (l ∘ p) (r ∘ p) +
      3/2 * (n * (log (Fintype.card G) - log s.card) + log (n * log (Fintype.card G) + 1)) := by
  let S := Fintype.piFinset (fun _ : Fin n => s)
  have hS : S.Nonempty := by
    obtain ⟨a,ha⟩ := hs
    exact ⟨fun _ => a,Fintype.mem_piFinset.mpr fun _ => ha⟩
  have hh : ∀ g ∈ S, ∃ d : Fin n → D, observed (Fin n) l g =
      observed (Fin n) l (observed (Fin n) p d) ∧
      observed (Fin n) r g = observed (Fin n) r (observed (Fin n) p d) := by
    intro g hg
    have ht (i : Fin n) := he _ (Fintype.mem_piFinset.mp hg i)
    choose d hd using ht
    exact ⟨d,funext fun i => (hd i).1,funext fun i => (hd i).2⟩
  have hh' := fee_translate hf hm (observed_homogeneous (Fin n) hl)
    (observed_homogeneous (Fin n) hr) (observed (Fin n) p) S hS hh
  have hw : S.card = s.card ^ n := by simp [S,Fintype.card_piFinset]
  have hu : observed (Fin n) l ∘ observed (Fin n) p = observed (Fin n) (l ∘ p) := rfl
  have hv : observed (Fin n) r ∘ observed (Fin n) p = observed (Fin n) (r ∘ p) := rfl
  rw [hu,hv,hw,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_pow,
    log_pow,log_pow,← mul_sub] at hh'
  unfold observed at hh'
  rw [fee_power hf hm,fee_power hf hm,Fintype.card_fin] at hh'
  exact hh'


theorem reverse_orbit (hf : LocalRules f) (hm : Multiplicative f)
    {l : G → I} {r : G → J} (hl : Homogeneous l) (hr : Homogeneous r) (p : D → G) :
    fee f l r ≤ fee f (l ∘ p) (r ∘ p) +
      3/2 * (extent (pair l r) - extent (pair l r ∘ p)) := by
  have hx : Homogeneous (pair l r) := by
    intro g a b h
    exact Prod.ext (hl g a b (congrArg Prod.fst h)) (hr g a b (congrArg Prod.snd h))
  obtain ⟨s,hv,hs⟩ := group_fraction hx p
  have h₀ := Fintype.card_pos (α:=G)
  have h₁ := volume_pos (pair l r)
  have h₂ := volume_pos (pair l r ∘ p)
  have h₃ : 0 < s.card := Nat.pos_of_mul_pos_left ((Nat.mul_pos h₂ h₀).trans_le hv)
  have h₄ : (volume (pair l r ∘ p):ℝ) * Fintype.card G ≤
      volume (pair l r) * (s.card:ℝ) := by exact_mod_cast hv
  have hb := log_le_log (by positivity) h₄
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at hb
  have ht := (log_affine_limit (log_nonneg (show (1:ℝ) ≤ Fintype.card G from
    by exact_mod_cast h₀))).const_mul (3/2:ℝ)
  have hu := (tendsto_const_nhds (x:=fee f (l ∘ p) (r ∘ p) +
      3/2 * (extent (pair l r) - extent (pair l r ∘ p)))).add ht
  rw [mul_zero,add_zero] at hu
  apply ge_of_tendsto hu
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have he := fee_translate_power hf hm hl hr p s (card_pos.mp h₃) (by
    intro g hg
    obtain ⟨d,hd⟩ := hs g hg
    exact ⟨d,congrArg Prod.fst hd,congrArg Prod.snd hd⟩) n
  have hnp : 0 < (n:ℝ) := by positivity
  rw [← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ hnp]
  unfold extent
  linarith only [he,mul_le_mul_of_nonneg_left hb hnp.le]

end ATG.Graphs
