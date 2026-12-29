module

public import ATG.Graphs.Dual
public import ATG.Graphs.PathNumber

/-! Copy cost in natural units, path word lengths and the pointwise exponential test. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {f : Evaluation}

theorem log_copy {q R : ℕ} (hf : LocalRules f) (hm : Multiplicative f) (hR : 0 < R)
    (X : Triple I J K) (hx : X ≠ 0) (h : I → Fin q) (l : J → Fin q) (r : J → K)
    (s : K → Finset (Fin q)) (hs : ∀ k, (s k).card ≤ R)
    (hl : ∀ i j k, X i j k ≠ 0 → h i = l j ∧ r j = k ∧ l j ∈ s k) :
    3/2*log (f (appendLabel X h)) ≤ 3/2*log (f X) + log R / 2 := by
  have ha : appendLabel X h ≠ 0 := by
    intro he
    apply hx
    funext i j k
    simpa [appendLabel] using congrFun (congrFun (congrFun he i) j) (k,h i)
  have hw := original_weight.mpr ⟨hf,hm⟩
  have ho := log_le_log (zero_lt_one.trans_le (weighted_pos hw ha))
    (copy_from_list (by norm_num) hw hR X h l r s hs hl)
  have hv := zero_lt_one.trans_le (weighted_pos hw hx)
  rw [log_mul hv.ne' (by positivity),log_rpow (by positivity)] at ho
  linarith

theorem positions_card (I J : Type) [Fintype I] [Fintype J] :
    Fintype.card (Positions I J) = 2*Fintype.card I + Fintype.card J := by
  simp [Positions,mul_comm]

theorem exponential_point {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (t : ℝ) :
    a*(1+t) - b*exp t ≤ a*log (a/b) := by
  rcases ha.eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
    exact sub_le_self _ (by positivity)
  have ht := negMulLog_le h.le (mul_pos hb (exp_pos t)).le
    (fun he => False.elim ((mul_pos hb (exp_pos t)).ne' he))
  rw [negMulLog_eq_neg,log_mul hb.ne' (exp_pos _).ne',log_exp] at ht
  rw [log_div h.ne' hb.ne']
  linarith

end ATG.Graphs
