module

public import ATG.Graphs.OneBit

/-! The binary half-erasure law is controlled by three copies of the uniform path. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {f : Evaluation}

def erased (e : Bool × Bool) : Option Bool := if e.2 then some e.1 else none

def halfLaw := marginal (pair erased Prod.fst) (flat (Bool × Bool))

def flash (i : Bool) (e : Bool × Bool) : Bool := decide (i = e.1) && e.2

theorem path_mixture (hf : Both f) :
    2*threeGain f (1/2) (1/4) ≤ 3*threeGain f (1/3) (1/3) := by
  let c := fun x y : Bool => if x then (if y then (0:ℝ) else 1) else 1/2
  have hc (x : ℝ) (h : 0 ≤ x) (h' : x ≤ 1) :
      three x ((1-x)/2) ∈ channelLaws Prod.fst Prod.snd c := by
    refine ⟨three_law h (by linarith) (by linarith),fun i j => ?_⟩
    rw [show pair (Prod.fst (α:=Bool) (β:=Bool)) Prod.snd = id from rfl,marginal_id,three_fst]
    cases i <;> cases j <;> simp [c,three,ATG.B.Cycle.cell] <;> ring
  have h₁ := hc (1/2) (by norm_num) (by norm_num)
  have h₂ := hc 0 (by norm_num) (by norm_num)
  norm_num at h₁ h₂
  have he : (2/3:ℝ) • three (1/2) (1/4) + (1/3:ℝ) • three 0 (1/2) = three (1/3) (1/3) := by
    funext ⟨i,j⟩
    cases i <;> cases j <;> norm_num [three,ATG.B.Cycle.cell]
  have h := (channel_concave hf.1.1 hf.1.2 _ _ c).2 h₁ h₂
    (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)
  rw [he,smul_eq_mul,smul_eq_mul] at h
  unfold threeGain
  linarith only [h,gain_nonneg hf Prod.fst Prod.snd h₂.1]

theorem half_gain (hf : Both f) :
    gain f Prod.snd Prod.fst halfLaw ≤ 3 * threeGain f (1/3) (1/3) := by
  have hu : ∀ a, ∃! i, flash i (a,false) ≠ flash i (a,true) := by
    intro a
    simp [flash]
  have hv : ∀ a b, erased a = erased b ↔ ∀ i, flash i a = flash i b := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> simp [erased,flash]
  have h := one_match hf.1.1 hf.1.2 flash hu erased hv
  rw [halfLaw,gain_push hf.1.1 hf.1.2 _ _ _ flat_law]
  refine h.trans (le_trans (le_of_eq ?_) (path_mixture hf))
  have hh (i : Bool) :
      gain f Prod.fst (flash i) (flat (Bool × Bool)) = threeGain f (1/2) (1/4) := by
    let r := fun e : Bool × Bool => decide (i ≠ e.1)
    have he : marginal (pair r (flash i)) (flat (Bool × Bool)) = three (1/2) (1/4) := by
      funext ⟨a,b⟩
      cases i <;> cases a <;> cases b <;>
        norm_num [flat,marginal,pair,r,flash,three,ATG.B.Cycle.cell,Fintype.sum_prod_type]
    rw [threeGain,← he,gain_push hf.1.1 hf.1.2 _ _ _ flat_law]
    apply gain_congr hf.1.1 hf.1.2 flat_law _ (fun _ _ => Iff.rfl)
    rintro ⟨a,b⟩ ⟨c,d⟩
    cases i <;> cases a <;> cases c <;> simp [pair,r]
  simp [hh,two_mul]

end ATG.Graphs
