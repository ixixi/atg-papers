module

public import ATG.Graphs.Symmetrize

/-! An entropy-free bound on the cost of taking all exact types, and
its consequence for an edge-transitive graph. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A Equiv Real Finset Filter Topology
open scoped Classical

variable {D E I J W : Type} [Fintype D] [Fintype E] [Fintype I] [Fintype J]
  [Fintype W] {f : Evaluation}

def partTensor (l : E → I) (r : E → J) (t : E → W) (w : W) : Triple I E J :=
  fun i e j => if t e = w then edges l r i e j else 0

omit [Fintype W] in
theorem part_bound (hm : MonotoneLocal f)
    (l : E → I) (r : E → J) (t : E → W) (w : W) (x : D → I) (y : D → J)
    (h : ∀ e, t e = w → ∃ d, x d = l e ∧ y d = r e) :
    f (partTensor l r t w) ≤ f (edges x y) := by
  let B := fun e => if he : t e = w then delta (h e he).choose else 0
  have he : partTensor l r t w = localImage delta B delta (edges x y) := by
    funext i e j
    by_cases ht : t e = w
    · have hh := (h e ht).choose_spec
      simp only [partTensor,ht,ite_true,localImage,B,dite_eq_left,delta,ite_mul,
        one_mul,zero_mul,Fintype.sum_ite_eq]
      simp [edges,hh]
    simp [partTensor,ht,localImage,B]
  rw [he]
  exact hm _ _ _ _

theorem fee_cover [Nonempty E] (hf : LocalRules f) (hp : Multiplicative f)
    (l : E → I) (r : E → J) (t : E → W) (c : ℝ)
    (h : ∀ e, f (partTensor l r t (t e)) ≤ exp (2/3*c)) :
    fee f l r ≤ c + 3/2 * log (Fintype.card W) := by
  have he : edges l r = ∑ w, partTensor l r t w := by
    funext i e j
    simp [partTensor]
  have hb : f (edges l r) ≤ Fintype.card W * exp (2/3*c) := by
    rw [he]
    apply (weighted_sum (by norm_num : (1:ℝ)/3 < 1) (original_weight.mpr ⟨hf,hp⟩) _ _).trans
    rw [← nsmul_eq_mul,← card_univ,← sum_const]
    apply sum_le_sum
    intro w _
    by_cases hw : w ∈ Set.range t
    · obtain ⟨e,rfl⟩ := hw
      exact h _
    have hz : partTensor l r t w = 0 := by
      funext i e j
      exact ite_eq_right (fun hh => hw ⟨e,hh⟩)
    rw [hz,zero_price hf.1 hf.2.2]
    exact (exp_pos _).le
  have : Nonempty W := Nonempty.map t ‹Nonempty E›
  have h₁ := Fintype.card_pos (α:=W)
  have hu := log_le_log (edges_pos hf hp l r) hb
  rw [log_mul (by positivity) (by positivity),log_exp] at hu
  rw [fee]
  linarith

omit [Fintype E] in
theorem tally_bound (w : D → E) (e : E) : tally w e ≤ Fintype.card D := Fintype.card_subtype_le _

variable [DecidableEq D] [DecidableEq E] [Nonempty E]

def histogram (w : D → E) (e : E) : Fin (Fintype.card D + 1) :=
  ⟨tally w e, Nat.lt_succ_of_le (tally_bound w e)⟩

theorem class_cover (hf : LocalRules f) (hp : Multiplicative f)
    (l : E → I) (r : E → J) (c : ℝ)
    (hc : ∀ w : D → E, classFee f (l ∘ w) (r ∘ w) ≤ c) :
    Fintype.card D * fee f l r ≤ c + 3/2 * (Fintype.card E * log (Fintype.card D + (1:ℝ))) := by
  rw [← fee_power hf hp]
  let T := E → Fin (Fintype.card D + 1)
  have he : log (Fintype.card T) = Fintype.card E * log (Fintype.card D + (1:ℝ)) := by
    simp [T,log_pow]
  rw [← he]
  apply fee_cover hf hp _ _ histogram c
  intro w
  apply (part_bound hf.1 _ _ _ _ (permWord (l ∘ w)) (permWord (r ∘ w)) ?_).trans
  · rw [← log_le_iff_le_exp (edges_pos hf hp _ _)]
    have hh := hc w
    unfold classFee fee at hh
    linarith
  intro u hu
  have h : tally u = tally w := funext fun i => congrArg Fin.val (congrFun hu i)
  obtain ⟨g,rfl⟩ := (permWord_iff w u).mpr h
  exact ⟨g,rfl,rfl⟩

omit [DecidableEq E] [Nonempty E] in
theorem empiricalFee_le [Nonempty D] (hf : LocalRules f) (hp : Multiplicative f)
    (l : E → I) (r : E → J) (w : D → E) :
    empiricalFee f (l ∘ w) (r ∘ w) ≤ fee f l r := by
  apply le_of_tendsto (empiricalFee_tendsto hf hp _ _)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hd := Fintype.card_pos (α := D)
  rw [div_le_iff₀ (by positivity),mul_comm]
  have h := classFee_le hf hp l r (copies w n)
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at h
  exact h

omit [DecidableEq E] in
theorem log_error_limit :
    Tendsto (fun n : ℕ => log ((n:ℝ)+1) / n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => log n / (n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have hv := (tendsto_const_nhds (x := log 2)).div_atTop ht
  have h := hv.add hu
  rw [add_zero] at h
  apply squeeze_zero' _ _ h
  · exact Eventually.of_forall fun n => div_nonneg (log_nonneg (by simp)) (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [← add_div, ← log_mul (by norm_num) (by linarith)]
  exact div_le_div_of_nonneg_right (log_le_log (by positivity) (by linarith)) (by positivity)

/-- A uniform edge law realizes the full tensor price for an
edge-transitive graph. Both endpoint permutations preserve their sides. -/
theorem transitive_exact (hf : LocalRules f) (hp : Multiplicative f)
    {l : E → I} {r : E → J} (h : ∀ a b, MapsEdge l r a b) :
    empiricalFee f l r = fee f l r := by
  apply le_antisymm (empiricalFee_le hf hp l r id)
  have ht := (log_error_limit.const_mul (Fintype.card E:ℝ)).const_mul (3/2:ℝ)
  have hu := (tendsto_const_nhds (x := empiricalFee f l r)).add ht
  rw [mul_zero,mul_zero,add_zero] at hu
  apply ge_of_tendsto hu
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have : NeZero n := ⟨hn.ne'⟩
  have hh := class_cover (D:=Fin n) hf hp l r (Fintype.card (Fin n) * empiricalFee f l r)
    (classFee_transitive hf hp h)
  rw [Fintype.card_fin] at hh
  have hnp : 0 < (n:ℝ) := by positivity
  rw [← mul_div_assoc,← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ hnp]
  linarith

end ATG.Graphs
