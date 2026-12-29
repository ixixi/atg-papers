module

public import ATG.Graphs.Bounds

/-! The graph value as an attained maximum of continuous type prices. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {A D I J : Type} [Fintype A] [Fintype D] [Fintype I] [Fintype J]
  {f : Evaluation} {p : A → ℝ}

theorem classFee_to_limit [DecidableEq D] [Nonempty D] (hf : LocalRules f)
    (hm : Multiplicative f) (x : D → I) (y : D → J) :
    classFee f x y ≤ Fintype.card D * empiricalFee f x y := by
  let e := (prodUnique D (Fin 1)).symm.trans (prodComm _ _)
  have h : classFee f x y = batch f x y 1 :=
    classFee_reindex hf hm e (fun _ => rfl) (fun _ => rfl)
  have hu := batch_le hf hm x y (Nat.zero_lt_one)
  rw [Nat.cast_one,one_mul,div_le_iff₀ (by positivity),mul_comm] at hu
  exact h.trans_le hu

theorem typePrice_le_fee (hf : LocalRules f) (hm : Multiplicative f)
    (l : A → I) (r : A → J) (hp : p ∈ laws A) :
    typePrice f l r p ≤ fee f l r := by
  have : Nonempty A := laws_nonempty hp
  apply le_of_tendsto (approx_limit hf hm l r hp)
  filter_upwards with n
  have : Nonempty (Sample n p) := sample_nonempty _ _
  exact empiricalFee_le hf hm l r (Sigma.fst : Sample n p → A)

theorem fee_le_of_types [Nonempty A] (hf : LocalRules f) (hm : Multiplicative f)
    (l : A → I) (r : A → J) (c : ℝ)
    (h : ∀ p ∈ laws A, typePrice f l r p ≤ c) :
    fee f l r ≤ c := by
  have ht := (log_error_limit.const_mul (Fintype.card A:ℝ)).const_mul (3/2:ℝ)
  have hu := (tendsto_const_nhds (x := c)).add ht
  rw [mul_zero,mul_zero,add_zero] at hu
  apply ge_of_tendsto hu
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have : NeZero n := ⟨hn.ne'⟩
  have hh := class_cover (D:=Fin n) hf hm l r (Fintype.card (Fin n) * c) (by
    intro w
    have he := h _ (empirical_mem w)
    rw [typePrice_empirical hf hm] at he
    exact (classFee_to_limit hf hm _ _).trans (mul_le_mul_of_nonneg_left he (by positivity)))
  rw [Fintype.card_fin] at hh
  have hnp : 0 < (n:ℝ) := by positivity
  rw [← mul_div_assoc,← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ hnp]
  linarith

theorem price_maximum [Nonempty A] (hf : LocalRules f) (hm : Multiplicative f)
    (l : A → I) (r : A → J) :
    ∃ p ∈ laws A, IsMaxOn (typePrice f l r) (laws A) p ∧ typePrice f l r p = fee f l r := by
  obtain ⟨p,hp,h⟩ := compact_laws.exists_isMaxOn nonempty_laws (typePrice_continuous hf hm l r)
  exact ⟨p,hp,h,le_antisymm (typePrice_le_fee hf hm l r hp)
    (fee_le_of_types hf hm l r _ (fun _ hq => h hq))⟩

end ATG.Graphs
