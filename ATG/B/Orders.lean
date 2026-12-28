module

public import ATG.B.Crown
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Perm

/-! Permutation bound for a diagonal of the induced cycle. -/
@[expose] public section
noncomputable section
namespace ATG.B.Orders
open Finset Crown
open scoped Classical

variable {t n : ℕ} {U A C : Finset (Fin t)}

def event (U A : Finset (Fin t)) :=
  univ.filter fun σ : Equiv.Perm (Fin t) => ∀ x ∈ A, ∀ y ∈ U \ A, σ x < σ y

theorem mem_event {σ : Equiv.Perm (Fin t)} : σ ∈ event U A ↔
    ∀ x ∈ A, ∀ y ∈ U \ A, σ x < σ y := by simp only [event,mem_filter,mem_univ,true_and]

def arrange (h : A ⊆ U) : (↥A ⊕ ↥(U \ A) ⊕ ↥Uᶜ) ≃ Fin t :=
  Equiv.ofBijective (fun v => Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val) v)
    (by
      constructor
      · rintro (⟨a,ha⟩|⟨a,ha⟩|⟨a,ha⟩) (⟨b,hb⟩|⟨b,hb⟩|⟨b,hb⟩) he <;>
          simp only [Sum.elim_inl,Sum.elim_inr] at he <;> subst b <;>
          try rfl
        · exact ((mem_sdiff.mp hb).2 ha).elim
        · exact (mem_compl.mp hb (h ha)).elim
        · exact ((mem_sdiff.mp ha).2 hb).elim
        · exact (mem_compl.mp hb (mem_sdiff.mp ha).1).elim
        · exact (mem_compl.mp ha (h hb)).elim
        · exact (mem_compl.mp ha (mem_sdiff.mp hb).1).elim
      · intro x
        by_cases ha : x ∈ A
        · exact ⟨.inl ⟨x,ha⟩,rfl⟩
        by_cases hu : x ∈ U
        · exact ⟨.inr (.inl ⟨x,mem_sdiff.mpr ⟨hu,ha⟩⟩),rfl⟩
        exact ⟨.inr (.inr ⟨x,mem_compl.mpr hu⟩),rfl⟩)

theorem compare (ha : A ⊆ U) (hc : C ⊆ U) (he : #C = #A) :
    #(event U C) ≤ #(event U A) := by
  let e : ↥A ≃ ↥C := Fintype.equivOfCardEq (by simpa using he.symm)
  let f : ↥(U \ A) ≃ ↥(U \ C) := Fintype.equivOfCardEq
    (by simp only [Fintype.card_coe,card_sdiff_of_subset ha,card_sdiff_of_subset hc,he])
  let τ := (arrange ha).symm.trans ((Equiv.sumCongr e
    (Equiv.sumCongr f (Equiv.refl _))).trans (arrange hc))
  apply card_le_card_of_injOn (fun σ => τ.trans σ)
  · intro σ hs
    apply mem_event.mpr
    intro x hx y hy
    have hx' : (arrange ha).symm x = .inl ⟨x,hx⟩ := (Equiv.symm_apply_eq _).mpr rfl
    have hy' : (arrange ha).symm y = .inr (.inl ⟨y,hy⟩) := (Equiv.symm_apply_eq _).mpr rfl
    simp only [τ,Equiv.trans_apply,hx',hy',Equiv.sumCongr_apply]
    exact mem_event.mp hs _ (e ⟨x,hx⟩).property _ (f ⟨y,hy⟩).property
  · intro σ _ π _ he
    apply Equiv.ext
    intro x
    obtain ⟨y,rfl⟩ := τ.surjective x
    exact congrArg (fun z : Equiv.Perm _ => z y) he

theorem cover (ha : A ⊆ U) : #(univ (α := Equiv.Perm (Fin t))) ≤
    (#U).choose #A * #(event U A) := by
  have hu : univ ⊆ (U.powersetCard #A).biUnion (event U) := by
    intro σ _
    obtain ⟨C,hc,hmin⟩ := exists_min_image (U.powersetCard #A)
      (fun V => V.sum (fun i => (σ i).val)) ⟨A,mem_powersetCard.mpr ⟨ha,rfl⟩⟩
    refine mem_biUnion.mpr ⟨C,hc,mem_event.mpr ?_⟩
    intro x hx y hy
    obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
    obtain ⟨hc₁,hc₂⟩ := mem_powersetCard.mp hc
    have hp : y ∉ C.erase x := fun h => hy' (mem_erase.mp h).2
    specialize hmin (insert y (C.erase x)) (mem_powersetCard.mpr
      ⟨insert_subset hy ((erase_subset _ _).trans hc₁),
       by rw [card_insert_of_notMem hp,card_erase_of_mem hx]; have := card_pos.mpr ⟨x,hx⟩; omega⟩)
    simp only [sum_insert hp] at hmin
    have := sum_erase_add C (fun i => (σ i).val) hx
    have hne : σ x ≠ σ y := fun h => hy' (σ.injective h ▸ hx)
    omega
  apply (card_le_card hu).trans
  apply card_biUnion_le.trans
  simpa using sum_le_card_nsmul (U.powersetCard #A) (fun C => #(event U C))
    #(event U A) (fun C h => compare ha (mem_powersetCard.mp h).1 (mem_powersetCard.mp h).2)

variable [NeZero n] {S T : Fin n → Finset (Fin t)}

theorem pairs (h : Inc S T) (J : Finset (Fin n))
    (hj : ∀ i ∈ J, i+1 ∉ J) :
    ∃ i, #J ≤ (#(S i) + (t - #(T i))).choose #(S i) := by
  let U := fun i => S i ∪ (T i)ᶜ
  have hd (i) : Disjoint (S i) (T i)ᶜ := disjoint_left.mpr (fun _ ha hb =>
    mem_compl.mp hb (((h _ _).mpr (Or.inl rfl)) ha))
  have he (i) : #(U i) = #(S i) + (t - #(T i)) := by
    unfold U
    rw [card_union_of_disjoint (hd i),card_compl,Fintype.card_fin]
  have cross {i j} (hi : i ∈ J) (h₁ : j ∈ J) (hne : i ≠ j) :
      ∃ x, x ∈ S i ∧ x ∈ U j \ S j := by
    have hf : ¬ S i ⊆ T j := fun he =>
      hj j h₁ (((h i j).mp he).resolve_left hne ▸ hi)
    obtain ⟨x,hx,hx'⟩ := not_subset.mp hf
    exact ⟨x,hx,mem_sdiff.mpr ⟨mem_union_right _ (mem_compl.mpr hx'),
      fun hh => hx' (((h j j).mpr (Or.inl rfl)) hh)⟩⟩
  let E := fun i => event (U i) (S i)
  have hp : (↑J : Set (Fin n)).PairwiseDisjoint E := by
    intro i hi j hj e
    obtain ⟨x,hx,hx'⟩ := cross hi hj e
    obtain ⟨y,hy,hy'⟩ := cross hj hi e.symm
    exact disjoint_left.mpr (fun _ hσ hτ =>
      lt_asymm (mem_event.mp hσ x hx y hy') (mem_event.mp hτ y hy x hx'))
  obtain ⟨i,_,hmin⟩ := exists_min_image univ (fun i => #(E i)) univ_nonempty
  refine ⟨i,?_⟩
  rw [← he]
  have h1 : #J * #(E i) ≤ #(univ (α := Equiv.Perm (Fin t))) := by
    calc
      _ = ∑ _ ∈ J, #(E i) := by simp
      _ ≤ ∑ j ∈ J, #(E j) := sum_le_sum (fun j _ => hmin j (mem_univ j))
      _ = #(J.biUnion E) := (card_biUnion hp).symm
      _ ≤ _ := card_le_univ _
  have h2 := cover (subset_union_left : S i ⊆ U i)
  apply Nat.le_of_mul_le_mul_right (h1.trans h2)
  by_contra! h0
  rw [Nat.eq_zero_of_le_zero h0,mul_zero] at h2
  exact (card_pos.mpr univ_nonempty).not_ge h2

theorem large (hn : 3 ≤ n) (h : Inc S T) :
    ∃ i, n / 2 ≤ (#(S i) + (t - #(T i))).choose #(S i) := by
  let f := fun i : Fin (n/2) => (⟨2*i.val,by omega⟩ : Fin n)
  have hf : Function.Injective f := by
    intro i j e
    replace e := congrArg Fin.val e
    change 2*i.val=2*j.val at e
    omega
  have hj : ∀ i ∈ univ.image f, i+1 ∉ univ.image f := by
    intro i hi hj
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨y,_,e⟩ := mem_image.mp hj
    replace e := congrArg Fin.val e
    rw [Fin.val_add,Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)] at e
    change 2*y.val=(2*x.val+1)%n at e
    rw [Nat.mod_eq_of_lt (by omega)] at e
    omega
  simpa only [card_image_of_injective _ hf,card_univ,Fintype.card_fin] using pairs h _ hj

theorem witness {P : Law} {s : ℝ} (hn : 3 ≤ n) (hs : 0 < s) (w : Win P n t s) :
    ∃ a b, a+b < t ∧ n/2 ≤ (a+b).choose a ∧ s ≤ (2*n:ℝ) * mass P t a b := by
  obtain ⟨S,T,h,hi⟩ := win_upper hs w
  obtain ⟨i,he⟩ := large hn h
  have := strict_inc hn h i
  have hh := card_le_univ (T i)
  rw [Fintype.card_fin] at hh
  exact ⟨_,_,by omega,he,hi i⟩

end ATG.B.Orders
