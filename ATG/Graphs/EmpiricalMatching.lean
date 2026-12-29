module

public import ATG.Graphs.Regularization

/-! Matching for joint laws represented on an arbitrary nonempty finite
sample space with the uniform measure. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Equiv Filter Topology Real Finset
open scoped Classical

variable {D I : Type} [Fintype D]

theorem tally_copies (x : D → I) (n : ℕ) (i : I) :
    tally (copies x n) i = n * tally x i := by
  let e : {d // copies x n d = i} ≃ Fin n × {d // x d = i} :=
    { toFun := fun d => (d.val.1, ⟨d.val.2,d.property⟩)
      invFun := fun p => ⟨(p.1,p.2.val),p.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [tally,Fintype.card_congr e,Fintype.card_prod,Fintype.card_fin]
  rfl

theorem empirical_copies (x : D → I) {n : ℕ} (hn : 0 < n) :
    empirical (copies x n) = empirical x := by
  funext i
  rw [empirical,tally_copies,empirical,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_mul]
  exact mul_div_mul_left _ _ (by positivity)

variable [Nonempty D] [DecidableEq D] [Fintype I] {f : Evaluation}

theorem extent_tendsto (x : D → I) :
    Tendsto (fun n => extent (permWord (copies x n)) / ((n:ℝ) * Fintype.card D))
      atTop (𝓝 (entropy (empirical x))) := by
  let m (n : ℕ) := (n:ℝ) * Fintype.card D
  have hd : (0:ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  have ht : Tendsto m atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hd
  have hg : Tendsto (fun n => log (m n) / m n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have hi : Tendsto (fun n => 1 / m n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  have hh := (hi.add hg).const_mul ((Fintype.card I:ℝ)+1)
  rw [add_zero,mul_zero] at hh
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hh
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have : NeZero n := ⟨hn.ne'⟩
  have h := extent_close (copies x n)
  rw [empirical_copies x hn,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at h
  have hm : 0 < m n := mul_pos (by positivity) hd
  change ‖_ / m n - _‖ ≤ _
  rw [Real.norm_eq_abs,← div_mul_cancel₀ (entropy (empirical x)) hm.ne',
    div_mul_eq_mul_div,← sub_div, abs_div, abs_of_pos hm,
    ← add_div,←mul_div_assoc]
  rw [mul_comm (entropy _)]
  exact div_le_div_of_nonneg_right h hm.le

variable {T : Type} {Y : T → Type} [Fintype T] [Nonempty T] [∀ i, Fintype (Y i)]

omit [Nonempty D] in
/-- Permuting the coordinates of a tuple before splitting it, or splitting
first and using the same permutation on every component, gives the same
fibres. -/
theorem batch_match (hf : LocalRules f) (hp : Multiplicative f)
    (z : D → I) (x : ∀ i, D → Y i) (n : ℕ) :
    batch f z (fun d i => x i d) n ≤
      (∑ i, batch f z (x i) n) - (Fintype.card T - (1:ℝ)) * extent (permWord (copies z n)) -
      ((∑ i, extent (permWord (copies (x i) n))) -
      extent (permWord (copies (fun d i => x i d) n))) / 2 := by
  have h := match_all hf hp (perm_homogeneous (copies z n))
    (fun i => permWord (copies (x i) n)) (fun i => perm_homogeneous _)
  have he : ∀ g h, permWord (copies (fun d i => x i d) n) g =
      permWord (copies (fun d i => x i d) n) h ↔
      (fun i => permWord (copies (x i) n) g) = (fun i => permWord (copies (x i) n) h) := by
    intro g h
    exact ⟨fun ht => funext fun i => funext fun d => congrFun (congrFun ht d) i,
      fun ht => funext fun d => funext fun i => congrFun (congrFun ht i) d⟩
  rw [batch,classFee,fee_congr hf.1 (fun _ _ => Iff.rfl) he,extent_congr he]
  exact h

/-- The common-variable inequality for rational joint laws, with natural
logarithms and no conditional independence requirement. -/
theorem empirical_match (hf : LocalRules f) (hp : Multiplicative f)
    (z : D → I) (x : ∀ i, D → Y i) :
    empiricalFee f z (fun d i => x i d) ≤
      (∑ i, empiricalFee f z (x i)) -
      (Fintype.card T - (1:ℝ)) * entropy (empirical z) -
      ((∑ i, entropy (empirical (x i))) - entropy (empirical (fun d i => x i d))) / 2 := by
  have h₁ := tendsto_finsetSum univ fun i _ => empiricalFee_tendsto hf hp z (x i)
  have h₂ := tendsto_finsetSum univ fun i _ => extent_tendsto (x i)
  apply le_of_tendsto_of_tendsto (empiricalFee_tendsto hf hp z (fun d i => x i d))
    ((h₁.sub ((extent_tendsto z).const_mul (Fintype.card T - (1:ℝ)))).sub
      ((h₂.sub (extent_tendsto (fun d i => x i d))).div_const 2))
  filter_upwards with n
  have h := div_le_div_of_nonneg_right (batch_match hf hp z x n)
    (show 0 ≤ (n:ℝ) * Fintype.card D by positivity)
  simp only [← sum_div]
  convert h using 1
  ring

end ATG.Graphs
