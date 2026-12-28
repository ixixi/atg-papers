module

public import ATG.B.Orders
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Perm

/-! Count the maximal chains meeting a crown on either side. -/
@[expose] public section
noncomputable section
namespace ATG.B.Chain
open Finset Crown Orders
open scoped Classical

variable {t n : ℕ} {A B C : Finset (Fin t)}

def hit (A : Finset (Fin t)) := event univ A

theorem nested {σ : Equiv.Perm (Fin t)} (ha : σ ∈ hit A) (hb : σ ∈ hit B) :
    A ⊆ B ∨ B ⊆ A := by
  by_contra! he
  obtain ⟨x,hx,hx'⟩ := not_subset.mp he.1
  obtain ⟨y,hy,hy'⟩ := not_subset.mp he.2
  exact lt_asymm (mem_event.mp ha x hx y (by simp [hy'])) (mem_event.mp hb y hy x (by simp [hx']))

theorem compare_hits (ha : A ⊆ B) (hc : C ⊆ B) (he : #C = #A) :
    #(hit A ∩ hit B) ≤ #(hit C ∩ hit B) := by
  let e : ↥C ≃ ↥A := Fintype.equivOfCardEq (by simpa using he)
  let f : ↥(B \ C) ≃ ↥(B \ A) := Fintype.equivOfCardEq
    (by simp only [Fintype.card_coe,card_sdiff_of_subset ha,card_sdiff_of_subset hc,he])
  let τ := (arrange hc).symm.trans ((Equiv.sumCongr e
    (Equiv.sumCongr f (Equiv.refl _))).trans (arrange ha))
  have map₁ (x) (hx : x ∈ C) : τ x ∈ A := by
    have hx' : (arrange hc).symm x = .inl ⟨x,hx⟩ := (Equiv.symm_apply_eq _).mpr rfl
    simp only [τ,Equiv.trans_apply,hx',Equiv.sumCongr_apply]
    exact (e ⟨x,hx⟩).property
  have map₂ (x) (hx : x ∈ B \ C) : τ x ∈ B \ A := by
    have hx' : (arrange hc).symm x = .inr (.inl ⟨x,hx⟩) := (Equiv.symm_apply_eq _).mpr rfl
    simp only [τ,Equiv.trans_apply,hx',Equiv.sumCongr_apply]
    exact (f ⟨x,hx⟩).property
  have map₃ (x) (hx : x ∉ B) : τ x ∉ B := by
    have hx' : (arrange hc).symm x = .inr (.inr ⟨x,mem_compl.mpr hx⟩) :=
      (Equiv.symm_apply_eq _).mpr rfl
    simp only [τ,Equiv.trans_apply,hx',Equiv.sumCongr_apply]
    exact hx
  apply card_le_card_of_injOn (fun σ => τ.trans σ)
  · intro σ hs
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hs
    refine mem_inter.mpr ⟨mem_event.mpr ?_,mem_event.mpr ?_⟩
    · intro x hx y hy
      refine mem_event.mp h₁ _ (map₁ x hx) (τ y) (mem_sdiff.mpr ⟨mem_univ _,?_⟩)
      by_cases h : y ∈ B
      · exact (mem_sdiff.mp (map₂ y (mem_sdiff.mpr ⟨h,(mem_sdiff.mp hy).2⟩))).2
      exact fun h' => map₃ y h (ha h')
    intro x hx y hy
    refine mem_event.mp h₂ (τ x) ?_ (τ y) (mem_sdiff.mpr ⟨mem_univ _,map₃ _ (mem_sdiff.mp hy).2⟩)
    by_cases h : x ∈ C
    · exact ha (map₁ _ h)
    exact (mem_sdiff.mp (map₂ _ (mem_sdiff.mpr ⟨hx,h⟩))).1
  · intro σ _ π _ he
    apply Equiv.ext
    intro x
    obtain ⟨y,rfl⟩ := τ.surjective x
    exact congrArg (fun z : Equiv.Perm _ => z y) he

theorem conditional (h : A ⊆ B) :
    (#B).choose #A * #(hit A ∩ hit B) ≤ #(hit B) := by
  let f := fun C => hit C ∩ hit B
  have hd : (↑(B.powersetCard #A) : Set _).PairwiseDisjoint f := by
    intro D hd C hc ne
    have he : #D = #C := (mem_powersetCard.mp hd).2.trans (mem_powersetCard.mp hc).2.symm
    apply disjoint_left.mpr
    intro σ h₁ h₂
    rcases nested (mem_inter.mp h₁).1 (mem_inter.mp h₂).1 with hl|hl
    · exact ne (eq_of_subset_of_card_le hl he.ge)
    exact ne (eq_of_subset_of_card_le hl he.le).symm
  calc
    _ = ∑ _ ∈ B.powersetCard #A, #(hit A ∩ hit B) := by simp
    _ ≤ ∑ C ∈ B.powersetCard #A, #(f C) := sum_le_sum fun _ hc =>
      compare_hits h (mem_powersetCard.mp hc).1 (mem_powersetCard.mp hc).2
    _ = #((B.powersetCard #A).biUnion f) := (card_biUnion hd).symm
    _ ≤ _ := card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)

theorem hit_count (A : Finset (Fin t)) :
    t.choose #A * #(hit A) = #(univ (α := Equiv.Perm (Fin t))) := by
  have hu : hit (univ (α := Fin t)) = univ := by ext; simp [hit,mem_event]
  exact le_antisymm (by simpa [hu] using conditional (subset_univ A))
    (by simpa [hit] using cover (subset_univ A))

theorem reverse_hits (A B : Finset (Fin t)) : #(hit A ∩ hit B) ≤ #(hit Aᶜ ∩ hit Bᶜ) := by
  have rev (σ : Equiv.Perm (Fin t)) (U : Finset (Fin t)) (h : σ ∈ hit U) :
      σ.trans Fin.revPerm ∈ hit Uᶜ := by
    apply mem_event.mpr
    intro x hx y hy
    exact Fin.rev_lt_rev.mpr (mem_event.mp h y (by simpa using hy) x
      (mem_sdiff.mpr ⟨mem_univ _,mem_compl.mp hx⟩))
  apply card_le_card_of_injOn (fun σ => σ.trans Fin.revPerm)
  · intro σ hs
    exact mem_inter.mpr ⟨rev σ A (mem_inter.mp hs).1,rev σ B (mem_inter.mp hs).2⟩
  intro σ _ π _ he
  exact Equiv.ext fun x => Fin.revPerm.injective (congrArg (fun z : Equiv.Perm _ => z x) he)

theorem increasing {i j : ℕ} (hi : i ≤ j) (hj : j ≤ t/2) : t.choose i ≤ t.choose j := by
  induction hi with
  | refl => rfl
  | @step k _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem interior {k : ℕ} (hk : 0 < k) (ht : k < t) : t ≤ t.choose k := by
  by_cases h : k ≤ t/2
  · exact (Nat.choose_one_right t).ge.trans (increasing hk h)
  rw [← Nat.choose_symm ht.le]
  exact (Nat.choose_one_right t).ge.trans (increasing (by omega) (by omega))

theorem overlap (ha : 0 < #A) (hb : #B < t) (h : A ⊂ B) :
    (t+1) * #(hit A ∩ hit B) ≤ #(hit A) + #(hit B) := by
  have hl := card_lt_card h
  have h₁ := (Nat.mul_le_mul_right _ (interior ha hl)).trans (conditional h.1)
  have h₂ : (t-#A) * #(hit A ∩ hit B) ≤ #(hit A) := by
    have he := conditional (compl_subset_compl.mpr h.1)
    rw [card_compl,card_compl,Fintype.card_fin,inter_comm] at he
    have hs := reverse_hits Aᶜ Aᶜ
    rw [inter_self,inter_self,compl_compl] at hs
    exact (Nat.mul_le_mul (interior (by omega) (by omega)) (reverse_hits A B)).trans (he.trans hs)
  exact (Nat.mul_le_mul_right _ (show t+1 ≤ t-#A + #B by omega)).trans
    (by rw [add_mul]; exact Nat.add_le_add h₂ h₁)

end ATG.B.Chain
