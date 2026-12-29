module

public import ATG.Graphs.Conditional
public import ATG.Graphs.Refinement

/-! Matching when exactly one bit is random on each fibre. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {A I : Type} [Fintype A] [Fintype I] [Nonempty A] [Nonempty I] {f : Evaluation}

def posterior : Option Bool → Bool → ℝ
  | none => flat Bool
  | some b => fun t => if t = b then 1 else 0

def symbol (u : A × Bool → Bool) (a : A) : Option Bool :=
  if u (a,false) = u (a,true) then some (u (a,false)) else none

theorem bit_channel (u : A × Bool → Bool) :
    flat (A × Bool) ∈ channelLaws Prod.fst u (posterior ∘ symbol u) := by
  refine ⟨flat_law,fun a b => ?_⟩
  rw [flat_fst,marginal,Fintype.sum_prod_type,sum_eq_single a]
  · cases h : u (a,false) <;> cases h' : u (a,true) <;> cases b <;>
      simp [pair,flat,h,h',symbol,posterior] <;> ring
  · intro c _ h
    simp [pair,h]
  · simp

omit [Fintype A] [Nonempty A] in
theorem bit_posterior (u : A × Bool → Bool) (a : A) :
    entropy (posterior (symbol u a)) =
      if u (a,false) ≠ u (a,true) then log 2 else 0 := by
  by_cases h : u (a,false) = u (a,true)
  · simp [symbol,h,posterior,entropy_eq]
  simp [symbol,h,posterior,flat_entropy]

theorem one_match {J : Type} [Fintype J] (hf : LocalRules f) (hm : Multiplicative f)
    (u : I → A × Bool → Bool) (hu : ∀ a, ∃! i, u i (a,false) ≠ u i (a,true)) :
    ∀ v : A × Bool → J, (∀ a b, v a = v b ↔ ∀ i, u i a = u i b) →
    gain f Prod.fst v (flat (A × Bool)) ≤ ∑ i, gain f Prod.fst (u i) (flat (A × Bool)) := by
  intro v hv
  have he : gain f Prod.fst v (flat (A × Bool)) = gain f Prod.fst (fun a i => u i a) (flat (A × Bool)) := by
    apply gain_congr hf hm flat_law (fun _ _ => Iff.rfl)
    intro a b
    rw [funext_iff]
    exact hv a b
  rw [he]
  apply gain_match hf hm _ _ flat_law
  have hi : Function.Injective (pair Prod.fst (fun a i => u i a)) := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    obtain ⟨rfl,h⟩ := Prod.mk.inj h
    obtain ⟨i,he,_⟩ := hu a
    cases x <;> cases y <;> first | rfl | exact (he (congrFun h i)).elim | exact (he (congrFun h.symm i)).elim
  rw [entropy_injection _ _ hi]
  simp only [entropy_channel_sum (bit_channel _),add_sub_cancel_left,Function.comp_apply,
    bit_posterior,flat_fst]
  rw [sum_comm]
  have he (a : A) : ∑ i, flat A a * (if u i (a,false) ≠ u i (a,true) then log 2 else 0) =
      flat A a * log 2 := by
    obtain ⟨i,hi,he⟩ := hu a
    rw [sum_eq_single i]
    · simp [hi]
    · intro j _ hj
      rw [ite_eq_right (fun h => hj (he j h)),mul_zero]
    · simp
  simp only [he,← sum_mul,flat_law.2,one_mul,flat_entropy,Fintype.card_prod,
    Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  rw [log_mul (by positivity) (by norm_num)]
  ring

end ATG.Graphs
