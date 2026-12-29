module

public import ATG.Graphs.PathNumber
public import ATG.Graphs.RowExample
public import ATG.Graphs.PairCount

/-! Numerical chains, one-row loss and exact counts used in the sampling argument. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {f : Evaluation}

theorem cycle_chain (hf : System f) :
    0.00176 < 0.00256 * log 2 ∧ 0.00256 * log 2 < cycleGain (middle f) 4096 := by
  constructor <;> linarith only [log_two_gt_d9,(cycle_number hf).1]

theorem cycle_information :
    information Prod.fst (stepEnd (bitStep 4096)) (flat (ZMod 4096 × Bool)) =
      11 * log 2 := by
  have hs : Function.Injective (pair Prod.fst (stepEnd (bitStep 4096))) :=
    cycle_simple (by norm_num)
  have he : marginal (stepEnd (bitStep 4096)) (flat (ZMod 4096 × Bool)) = flat (ZMod 4096) := by
    let e : Equiv.Perm (ZMod 4096 × Bool) :=
      { toFun := fun x => (stepEnd (bitStep 4096) x,x.2)
        invFun := fun x => (x.1-bitStep 4096 x.2,x.2)
        left_inv := by rintro ⟨x,j⟩; simp [stepEnd]
        right_inv := by rintro ⟨x,j⟩; simp [stepEnd] }
    apply Eq.trans _ (flat_fst (I:=Bool))
    funext i
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  rw [information,entropy_injection _ _ hs,flat_fst,he,flat_entropy,flat_entropy,
    Fintype.card_prod,Fintype.card_bool,ZMod.card,Nat.cast_mul,Nat.cast_ofNat,
    log_mul (by positivity) (by positivity)]
  have hl : log ((4096:ℕ):ℝ) = 12 * log 2 := by
    rw [show (4096:ℕ) = 2^12 by norm_num,Nat.cast_pow,log_pow]
    norm_num
  norm_num at hl ⊢
  linarith

theorem row_log_gain (hf : Both f) (k : ℕ) :
    fee f (rowLeft k) (rowRight k) - log (largeSize k) ≤
      3/2*log (1+(largeSize k)^(-(2/3:ℝ))) ∧
    3/2*log (1+(largeSize k)^(-(2/3:ℝ))) ≤ 3/2*(largeSize k)^(-(2/3:ℝ)) := by
  have hl := large_pos k
  have ht : 0 < (largeSize k)^(2/3:ℝ) := by positivity
  have h := log_le_log (edges_pos hf.1.1 hf.1.2 (rowLeft k) (rowRight k)) (row_cost hf k)
  have hg := log_le_sub_one_of_pos (div_pos (add_pos ht one_pos) ht)
  have he : 1+(largeSize k)^(-(2/3:ℝ)) =
      ((largeSize k)^(2/3:ℝ)+1)/(largeSize k)^(2/3:ℝ) := by
    rw [add_div,div_self ht.ne',rpow_neg hl.le,one_div]
  rw [he,log_div (by positivity) ht.ne',log_rpow hl,fee,rpow_neg hl.le,← one_div]
  rw [log_div (by positivity) ht.ne',log_rpow hl,add_div,div_self ht.ne'] at hg
  constructor <;> linarith only [hg,h]

variable {L E I J : Type} [Fintype L] [DecidableEq L] [Fintype E] [Fintype I] [Fintype J]
  [Nonempty E] [Nonempty I] [Nonempty J] {x : E → I} {y : E → J}

theorem uniform_chi_identity (J : Type) [Fintype J] [Nonempty J] (x : E → I) :
    (∑ i, (marginal x (flat E) i - flat I i)^2 / flat I i) =
      (meanSquare J x - (holes E I J)^2) / (1-holes E I J)^2 := by
  rw [eq_div_iff (sq_pos_of_pos (sub_pos.mpr (holes_lt E I J))).ne',sum_mul,← variance_formula]
  apply sum_congr rfl
  intro i _
  have he : (marginal x (flat E) i - flat I i) * (1-holes E I J) =
      -(flat I i * (rowMiss J x i - holes E I J)) := by linarith only [row_flat J x i]
  rw [div_mul_eq_mul_div,← mul_pow,he,neg_sq,mul_pow]
  have h := flat_pos i
  field_simp

theorem puncture_counts (h : 1 < sideLength L) (a b : L) (i j : Bool) :
    marginal (pair (isMark a ∘ Prod.fst) (isMark b ∘ Prod.snd)) (puncture a b) (i,j) =
      if i && j then 0 else if i || j then sideLength L-1 else (sideLength L-1)^2 := by
  have he := congrFun (puncture_three h a b) (i,j)
  rw [marginal_normalized,puncture_total,div_eq_iff (by nlinarith : (sideLength L)^2-1 ≠ 0)] at he
  rw [he]
  have hl : 0 < sideLength L+1 := by linarith
  cases i <;> cases j <;> simp [three,ATG.B.Cycle.cell,leafMass] <;> field_simp <;> ring

theorem credit_total (hi : Function.Injective (pair x y)) (h : 0 < holes E I J) :
    drawMean (fun s t => ∑ z : L × L, credit (fun w => hit x y w s t) z) =
    (sideLength L)^2 * holes E I J * (1-(sideLength L-1)*scatter x y-(sideLength L-1)^2*holes E I J) := by
  rw [drawMean_sum]
  simp only [credit_exact hi h,sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_pow,
    ← pow_two,sideLength,mul_assoc]

theorem credit_cases {m : L → ℝ} (hm : ∀ z, m z = 0 ∨ m z = 1) :
    ((∃ z, ∀ w, m w = if w=z then 1 else 0) → (∑ z, credit m z) = 1) ∧
    (¬(∃ z, ∀ w, m w = if w=z then 1 else 0) → (∑ z, credit m z) ≤ 0) := by
  constructor
  · rintro ⟨z,he⟩
    rw [sum_eq_single z]
    · have ht : ∀ w, (if w=z then 0 else m z * m w) = 0 := by
        intro w
        by_cases hw : w=z <;> simp [hw,he w]
      simp only [credit,ht,sum_const_zero]
      simp [he z]
    · intro w _ hw
      simp [credit,he w,hw]
    simp
  exact fun hn => sum_nonpos fun z _ => le_of_not_gt fun hz => hn ⟨z,credit_unique hm hz⟩

end ATG.Graphs
