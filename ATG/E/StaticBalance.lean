module

public import ATG.E.Stationary
public import ATG.E.GeneralSplit

/-! Exact integral scheduling at prescribed input and output multiplicities. -/

@[expose] public section

namespace ATG.Projective
open Finset
noncomputable section

variable {K : Type*} [Field K] {I X : Type} [DecidableEq X]
  {A : I → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
variable {D : ∀ i, A i → Plane K} {E : ∀ i, A i → X}

def Balanced (E : ∀ i, A i → X) (s t : Stock X) : Prop :=
  ∃ a b, Bundle (UnitLoss E) a b ∧ t+a ≤ s+b

variable {s t p q : Stock X}

theorem balance_thin (h : t ≤ s) : Balanced E s t :=
  ⟨0,0,bundle_zero _,by simpa⟩

theorem Balanced.parallel (a : Balanced E s t) (b : Balanced E p q) :
    Balanced E (s+p) (t+q) := by
  obtain ⟨u,v,hu,he⟩ := a
  obtain ⟨u',v',hu',he'⟩ := b
  refine ⟨u+u',v+v',bundle_add hu hu',?_⟩
  convert add_le_add he he' using 1 <;> ac_rfl

theorem Balanced.chain (a : Balanced E s t) (b : Balanced E t q) : Balanced E s q := by
  obtain ⟨u,v,hu,he⟩ := a
  obtain ⟨u',v',hu',he'⟩ := b
  refine ⟨u+u',v+v',bundle_add hu hu',fun x => ?_⟩
  have h₁ := he x
  have h₂ := he' x
  simp only [Pi.add_apply] at *
  omega

theorem pieces_balance (E : ∀ i, A i → X) (i : I) {u v : Stock (A i)} {L : ℕ}
    (h : Pieces L u v) : Balanced E (scatter (E i) u) (scatter (E i) v) := by
  have he (a b : Stock (A i)) :
      scatter (E i) (a+b) = scatter (E i) a + scatter (E i) b := by
    funext x
    simp [scatter,← sum_add_distrib]
    exact sum_congr rfl fun y _ => by split <;> simp
  induction h with
  | keep s => exact balance_thin le_rfl
  | add J O _ hc _ ih =>
    rw [he,he]
    exact Balanced.parallel ⟨_,_,bundle_one ⟨i,J,O,hc,rfl,rfl⟩,(add_comm ..).le⟩ ih

theorem stage_balance (hd : Directions D) (h : Simultaneous E D s t) : Balanced E s t := by
  induction h with
  | line i h =>
    obtain ⟨_,hc,hm⟩ := (alphabet_iff (hd.1 i) (hd.2 i)).mp h
    exact pieces_balance E i (alphabet_split hc hm)
  | thin a => exact balance_thin a
  | sum _ _ a b => exact a.parallel b
  | trim _ h a => exact a.chain (balance_thin h)

theorem execution_balance (hd : Directions D) {k : ℕ} (h : Exec (Simultaneous E D) k s t) :
    Balanced E s t := by
  induction h with
  | zero h => exact balance_thin h
  | step _ b ih => exact ih.chain (stage_balance hd b)

variable [Fintype X]

theorem static_iff (hd : Directions D) :
    Balanced E s t ↔ ∃ k, Exec (Simultaneous E D) k s t ∧
      (∑ x, t x) + k ≤ ∑ x, s x := by
  constructor
  · rintro ⟨_,_,ha,hb⟩
    exact bundle_runs hd ha hb
  · rintro ⟨_,h,_⟩
    exact execution_balance hd h

theorem compress_execution (hd : Directions D) {k : ℕ}
    (h : Exec (Simultaneous E D) k s t) :
    ∃ n, Exec (Simultaneous E D) n s t ∧ (∑ x, t x) + n ≤ ∑ x, s x :=
  (static_iff hd).mp (execution_balance hd h)

end
end ATG.Projective
