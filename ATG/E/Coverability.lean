module

public import ATG.E.StaticBalance

/-! Sequential Petri firings with a lower bound on the final marking. -/

@[expose] public section

namespace ATG.Projective
open Finset
noncomputable section

variable {X : Type} {M : Stock X → Stock X → Prop} {s t u v : Stock X}

/-- Each transition consumes and produces exactly its prescribed marking.
Only the stopping condition allows surplus. -/
inductive Coverable (M : Stock X → Stock X → Prop) : Stock X → Stock X → Prop
  | stop {s t : Stock X} (h : t ≤ s) : Coverable M s t
  | fire {u v r t : Stock X} (h : M u v) (g : Coverable M (v+r) t) : Coverable M (u+r) t

theorem Coverable.carry (h : Coverable M s t) (r : Stock X) :
    Coverable M (s+r) (t+r) := by
  induction h with
  | stop a => exact .stop (add_le_add_left a _)
  | fire a _ ih =>
    rw [add_assoc] at ih ⊢
    exact .fire a ih

theorem Coverable.trim (h : Coverable M s t) (a : u ≤ t) : Coverable M s u := by
  induction h with
  | stop b => exact .stop (a.trans b)
  | fire b _ ih => exact .fire b (ih a)

theorem Coverable.chain (h : Coverable M s t) (a : Coverable M t u) : Coverable M s u := by
  induction h with
  | @stop s t b =>
    obtain ⟨r,hr⟩ := exists_add_of_le b
    rw [hr]
    exact (a.carry r).trim (le_add_of_nonneg_right (fun _ => Nat.zero_le _))
  | fire b _ ih => exact .fire b (ih a)

theorem cover_rule (M : Stock X → Stock X → Prop) : ParallelRule (Coverable M) := by
  refine ⟨.stop,?_,.trim⟩
  intro s t u v a b
  apply (a.carry u).chain
  rw [add_comm t,add_comm t]
  exact b.carry t

theorem cover_iff_balance [DecidableEq X] [Fintype X] (hm : CanShorten M) :
    Coverable M s t ↔ ∃ a b, Bundle M a b ∧ t+a ≤ s+b := by
  constructor
  · intro h
    induction h with
    | stop a => exact ⟨0,0,bundle_zero _,by simpa⟩
    | @fire u v r t hb _ ih =>
      obtain ⟨a,b,he,hg⟩ := ih
      refine ⟨u+a,v+b,bundle_add (bundle_one hb) he,fun x => ?_⟩
      have hh := hg x
      simp only [Pi.add_apply] at *
      omega
  · rintro ⟨_,_,⟨J,_,a,b,ha,rfl,rfl⟩,h⟩
    have hr {u v : Stock X} (hu : M u v) : Coverable M u v := by
      simpa using (Coverable.fire (r := 0) hu (.stop le_rfl))
    have he := schedule (cover_rule M) hm hr (fun j _ => ha j) h
    clear h
    generalize (univ : Finset J).card = n at he
    induction he with
    | zero a => exact .stop a
    | step _ a ih => exact ih.chain a

variable {I : Type} {A : I → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [DecidableEq X] [Fintype X] {E : ∀ i, A i → X}
    {K : Type*} [Field K] {D : ∀ i, A i → Plane K}

theorem cover_iff (hd : Directions D) :
    Coverable (UnitLoss E) s t ↔ ∃ h, Exec (Simultaneous E D) h s t := by
  rw [cover_iff_balance (unit_shorten E)]
  change Balanced E s t ↔ _
  exact ⟨fun h => (static_iff hd).mp h |>.imp fun _ p => p.1,
    fun ⟨_,h⟩ => execution_balance hd h⟩

end
end ATG.Projective
