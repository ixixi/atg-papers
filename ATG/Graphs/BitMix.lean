module

public import ATG.Graphs.Erase

/-! A fixed posterior kernel after discarding all but the erasure symbol or the known bit. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {A I : Type} [Fintype A] [Fintype I] [Nonempty A] {f : Evaluation}

def bitJoint (u : A × Bool → Bool) :=
  marginal (pair (symbol u ∘ Prod.fst) u) (flat (A × Bool))

def symJoint (u : A × Bool → Bool) :=
  (1/2:ℝ) • bitJoint u + (1/2:ℝ) • bitJoint (Bool.not ∘ u)

def maskJoint (e : Prop) (p : Option Bool × Bool) : ℝ :=
  if p.1 = (if e then none else some p.2) then 1/2 else 0

theorem mask_erased :
    maskJoint True ∈ channelLaws Prod.fst Prod.snd posterior := by
  constructor
  · constructor
    · exact fun z => by simp [maskJoint]; split <;> norm_num
    norm_num [maskJoint,Fintype.sum_prod_type,Fintype.sum_option]
  rintro (_|b) c
  · cases c <;> norm_num [marginal,pair,posterior,flat,maskJoint,Fintype.sum_prod_type,Fintype.sum_option]
  cases b <;> cases c <;> norm_num [marginal,pair,maskJoint,Fintype.sum_prod_type,Fintype.sum_option]

theorem mask_half (p : Option Bool × Bool) :
    halfLaw p = (maskJoint True p + maskJoint False p) / 2 := by
  obtain ⟨o,c⟩ := p
  cases o with
  | none => cases c <;> norm_num [halfLaw,erased,marginal,pair,flat,maskJoint,Fintype.sum_prod_type]
  | some b => cases b <;> cases c <;> norm_num [halfLaw,erased,marginal,pair,flat,maskJoint,Fintype.sum_prod_type]

theorem sym_channel (u : A × Bool → Bool) :
    symJoint u ∈ channelLaws Prod.fst Prod.snd posterior :=
  convex_channel _ _ posterior (channel_push (channel_transform _ (bit_channel u)))
    (channel_push (channel_transform _ (bit_channel (Bool.not ∘ u))))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

theorem sym_gain (hf : LocalRules f) (hm : Multiplicative f) (u : A × Bool → Bool) :
    gain f Prod.fst u (flat (A × Bool)) ≤ gain f Prod.fst Prod.snd (symJoint u) := by
  have hh (v : A × Bool → Bool) :
      gain f Prod.fst Prod.snd (bitJoint v) = gain f Prod.fst v (flat (A × Bool)) := by
    rw [bitJoint,gain_push hf hm _ _ _ flat_law,gain_refine hf hm (bit_channel v)]
    rfl
  have he : gain f Prod.fst (Bool.not ∘ u) (flat (A × Bool)) = gain f Prod.fst u (flat (A × Bool)) := by
    apply gain_congr hf hm flat_law (fun _ _ => Iff.rfl)
    intro a b
    simp
  have h := (channel_concave hf hm _ _ posterior).2
    (show bitJoint u ∈ _ from channel_push (channel_transform _ (bit_channel u)))
    (show bitJoint (Bool.not ∘ u) ∈ _ from channel_push (channel_transform _ (bit_channel _)))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [hh,hh,he,smul_eq_mul] at h
  unfold symJoint
  linarith only [h]

theorem sym_value (u : A × Bool → Bool) (p : Option Bool × Bool) :
    symJoint u p = ∑ a, flat A a * maskJoint (u (a,false) ≠ u (a,true)) p := by
  obtain ⟨o,c⟩ := p
  have hh (v : A × Bool → Bool) :
      bitJoint v (o,c) = ∑ a, (if symbol v a = o then flat A a else 0) * posterior o c := by
    rw [bitJoint,(channel_transform _ (bit_channel v)).2,push_twice,flat_fst,marginal,sum_mul]
    congr!
  simp only [symJoint,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hh,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  have ht (x y : Bool) (z : Option Bool) (b : Bool) (w : ℝ) :
      1/2 * ((if (if x = y then some x else none) = z then w else 0) * posterior z b) +
      1/2 * ((if (if (!x) = (!y) then some (!x) else none) = z then w else 0) * posterior z b) =
      w * maskJoint (x ≠ y) (z,b) := by
    cases z with
    | none => cases x <;> cases y <;> simp [posterior,maskJoint,flat] <;> ring
    | some t => cases x <;> cases y <;> cases t <;> cases b <;>
        simp [posterior,maskJoint] <;> ring
  simp only [symbol,Function.comp_apply]
  refine Eq.trans ?_ (ht (u (a,false)) (u (a,true)) o c (flat A a))
  congr!

end ATG.Graphs
