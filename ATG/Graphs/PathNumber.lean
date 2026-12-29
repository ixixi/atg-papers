module

public import ATG.Graphs.Gray
public import ATG.Graphs.ErasureMatch
public import ATG.Graphs.CycleNumber
public import ATG.Graphs.Effective

/-! Explicit stability on the three-edge path and on induced paths in arbitrary graphs. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {f : Evaluation}

theorem cycle_to_path (hf : Both f) {k : ℕ} (hk : 2 ≤ k) :
    cycleGain f (2^k) ≤ 6*((k:ℝ)-1)*threeGain f (1/3) (1/3) := by
  obtain ⟨I,_,hI,w,hi,hw⟩ := cyclic_code k (by omega)
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let u := fun i (e : ZMod (2^k) × Bool) => w (stepEnd (bitStep (2^k)) e) i
  have hu (a) : ∃! i, u i (a,false) ≠ u i (a,true) := by
    simpa [u,stepEnd,bitStep,oneChange] using hw a
  have hv : ∀ a b, stepEnd (bitStep (2^k)) a = stepEnd (bitStep (2^k)) b ↔
      ∀ i, u i a = u i b := by
    intro a b
    exact ⟨fun h i => congrFun (congrArg w h) i,fun h => hi (funext h)⟩
  have h := erase_match hf.1.1 hf.1.2 (hI.symm ▸ hk : 2 ≤ Fintype.card I) u hu _ hv
    (gain_nonneg hf _ _ mask_erased.1)
  have hm : 2 ≤ 2^k := by
    exact le_trans (by norm_num : 2 ≤ (2:ℕ)^2) (Nat.pow_le_pow_right (by norm_num) hk)
  rw [(cycle_flat hf hm).1,hI,← gain_reverse] at h
  have he := half_gain (both_reverse hf)
  rw [three_reverse hf (by norm_num) (by norm_num) (by norm_num)] at he
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  apply h.trans
  linarith only [mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 2*((k:ℝ)-1))]

theorem path_number (hf : System f) : 1/37500 < threeGain (middle f) (1/3) (1/3) := by
  have h := cycle_to_path hf.2 (k:=12) (by norm_num)
  norm_num only [Nat.cast_ofNat,show (2:ℕ)^12 = 4096 by norm_num] at h
  linarith only [h,(cycle_number hf).2]

open ATG.B

variable {E I J : Type} [Fintype E] [Fintype I] [Fintype J] [Nonempty E] {p : E → ℝ}
  {x : E → I} {y : E → J} {z a b : E}

theorem graph_number (hf : System f) (hp : p ∈ laws E) (hi : Function.Injective (pair x y))
    (h : Path x y z a b) (hm : IsMaxOn (score x y) (laws E) p) :
    1/(12500*Fintype.card E * (pathDegree x z a * pathDegree y z b)^((2:ℝ)/3)) <
      fee (middle f) x y - score x y p ∧
    1/(12500*(Fintype.card E:ℝ)^((7:ℝ)/3)) <
      fee (middle f) x y - score x y p := by
  have hx := (path_degree x z a).1
  have hy := (path_degree y z b).1
  have ht : 1/12500 < 3*threeGain (middle f) (1/3) (1/3) := by linarith only [path_number hf]
  constructor
  · apply lt_of_lt_of_le _ (effective_gain hf.2 hp hi h hm)
    rw [mul_assoc,div_mul_eq_div_div]
    exact div_lt_div_of_pos_right ht (by positivity)
  apply lt_of_lt_of_le _ (polynomial_gap hf.2 hp hi h hm)
  rw [div_mul_eq_div_div]
  exact div_lt_div_of_pos_right ht (by positivity)

theorem corner_number (hf : System f) {q : I × J → ℝ} (hp : q ∈ laws (I × J))
    {r : Bool → I} {s : Bool → J} (hr : Function.Injective r) (hs : Function.Injective s)
    {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h₁ : q (r false,s false) = x) (h₂ : q (r false,s true) = y)
    (h₃ : q (r true,s false) = z) (h₄ : q (r true,s true) = 0) :
    commonWeight x y z / 12500 < gain (middle f) Prod.fst Prod.snd q := by
  have h := minor_power hf.2 hp hr hs hx hy hz le_rfl h₁ h₂ h₃ h₄ (by norm_num : 0 < 1)
  rw [mul_zero,zero_div,pow_one,add_zero,pow_one,tilted_zero,Nat.cast_one,one_mul] at h
  have ht := mul_lt_mul_of_pos_left (path_number hf) (weight_pos hx hy hz)
  unfold threeGain at ht
  linarith only [h,ht]

end ATG.Graphs
