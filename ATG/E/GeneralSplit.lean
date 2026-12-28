module

public import ATG.E.Interpolation
public import ATG.E.LineSplit

/-! Splitting arbitrary finite alphabets by carrying remainders. -/

@[expose] public section

namespace ATG.Projective
open Finset
noncomputable section

variable {A : Type} [DecidableEq A] {s t : A → ℕ} {L : ℕ}

theorem carry_alphabet (h : ∀ i, s i ≤ t i + (L+1) ∧ t i ≤ s i + (L+1)) (T : Finset A) :
    ∃ (d : A → Fin 3) (r : ℕ), r < L+1 ∧
      (∑ i ∈ T, s i) + T.card * (L+1) =
        (∑ i ∈ T, t i) + r + (∑ i ∈ T, (d i).val) * (L+1) ∧
      ∀ i ∈ T, Remains (s i) (t i) L ((d i).val-1) (1-(d i).val) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,0,by simp⟩
  | @insert a T ha ih =>
    obtain ⟨d,r,hr,he,hm⟩ := ih
    obtain ⟨e,u,hu,hu',g⟩ := carry_digit hr (h a)
    let f := Function.update d a e
    have hf (i) (hi : i ∈ T) : f i = d i :=
      Function.update_of_ne (show i ≠ a by rintro rfl; contradiction) _ _
    refine ⟨f,u,hu,?_,?_⟩
    · rw [sum_insert ha,sum_insert ha,sum_insert ha,card_insert_of_notMem ha,
        show f a = e by simp [f],sum_congr rfl (fun i hi => congrArg Fin.val (hf i hi)),
        add_mul,add_mul,one_mul]
      omega
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · simpa [f]
    rw [hf i hi]
    exact hm i hi

variable [Fintype A]

theorem peel_letters (hs : (∑ i, s i) = (∑ i, t i)+(L+1))
    (h : ∀ i, s i ≤ t i + (L+1) ∧ t i ≤ s i + (L+1)) :
    ∃ I O : Finset A, Disjoint I O ∧ I.card = O.card+1 ∧
      ∀ i, Remains (s i) (t i) L (unitList I i) (unitList O i) := by
  obtain ⟨d,r,hr,he,hm⟩ := carry_alphabet h univ
  let I := univ.filter fun i => (d i).val = 2
  let O := univ.filter fun i => (d i).val = 0
  have hi (i : A) : unitList I i = (d i).val - 1 ∧ unitList O i = 1 - (d i).val := by
    simp [I,O,unitList]
    split_ifs <;> omega
  refine ⟨I,O,disjoint_left.mpr (fun i ha hb => by simp [I,O] at ha hb; omega),?_,
    fun i => by rw [(hi i).1,(hi i).2]; exact hm i (mem_univ _)⟩
  have hc : (univ : Finset A).card + 1 = ∑ i : A, (d i).val := by
    have h' : ((univ : Finset A).card + 1) * (L+1) = r + (∑ i : A, (d i).val)*(L+1) := by
      rw [add_mul,one_mul]; omega
    have hh := congrArg (fun x => x / (L+1)) h'
    simpa only [Nat.add_mul_div_right r _ (Nat.succ_pos L), Nat.div_eq_of_lt hr,
      Nat.mul_div_cancel _ (Nat.succ_pos L), zero_add] using hh
  have hh := sum_congr (s₁ := univ) rfl (fun i _ =>
    show (d i).val + unitList O i = unitList I i + 1 by have := hi i; omega)
  simp [sum_add_distrib,unitList] at hh
  rw [card_univ] at hc
  omega

inductive Pieces : ℕ → (A → ℕ) → (A → ℕ) → Prop
  | keep (s : A → ℕ) : Pieces 0 s s
  | add (I O : Finset A) (hd : Disjoint I O) (hc : I.card = O.card+1)
      {L : ℕ} {s t : A → ℕ} (h : Pieces L s t) :
      Pieces (L+1) (unitList I + s) (unitList O + t)

theorem alphabet_split (hs : (∑ i, s i) = (∑ i, t i)+L)
    (h : ∀ i, s i ≤ t i+L ∧ t i ≤ s i+L) : Pieces L s t := by
  induction L generalizing s t with
  | zero =>
    have he : s = t := funext fun i => by have := h i; omega
    exact he ▸ Pieces.keep s
  | succ L ih =>
    obtain ⟨I,O,hd,hc,hg⟩ := peel_letters hs h
    have es : unitList I + (s-unitList I) = s :=
      funext fun i => Nat.add_sub_of_le (hg i).1
    have et : unitList O + (t-unitList O) = t :=
      funext fun i => Nat.add_sub_of_le (hg i).2.1
    have hm : (∑ i, (s-unitList I) i) = (∑ i, (t-unitList O) i)+L := by
      rw [← es,← et] at hs
      simp only [Pi.add_apply,sum_add_distrib] at hs
      have hu (J : Finset A) : (∑ i, unitList J i) = J.card := by simp [unitList]
      rw [hu,hu] at hs
      omega
    exact es ▸ et ▸ Pieces.add I O hd hc (ih hm fun i => (hg i).2.2)

variable {K : Type*} [Field K] {D : A → Plane K}

theorem Pieces.realizes (hd : ∀ a b, a ≠ b → bracket (D a) (D b) ≠ 0)
    (h : Pieces L s t) : Realizes K D s t := by
  induction h with
  | keep s => exact realizes_keep D s
  | add I O _ hc _ ih => exact (interpolate_move hd hc).parallel ih

theorem alphabet_iff (hn : ∀ i, D i ≠ 0)
    (hd : ∀ a b, a ≠ b → bracket (D a) (D b) ≠ 0) :
    Realizes K D s t ↔ ∃ L : ℕ, (∑ i, s i) = (∑ i, t i)+L ∧
      ∀ i, s i ≤ t i+L ∧ t i ≤ s i+L := by
  constructor
  · intro a
    obtain ⟨h₁,h₂⟩ := alphabet_losses hn hd a
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le h₁
    exact ⟨n,hn,fun i => by have := h₂ i; omega⟩
  · rintro ⟨_,h₁,h₂⟩
    exact (alphabet_split h₁ h₂).realizes hd

end
end ATG.Projective
