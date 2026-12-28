module

public import ATG.B.Cycle
public import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Algebra.Group.Fin.Basic

/-! A Sperner bound for inducing a cycle, even with randomized endpoint tests. -/
@[expose] public section
noncomputable section

namespace ATG.B.Cycle

open Finset

variable {n t : ℕ} {x y z : ℝ}

def ones (u : Word t) := univ.filter (fun i => u i = true)
def zeros (v : Word t) := univ.filter (fun i => v i = false)

theorem support (hz : 0 < z) (hx : 0 < x) (hy : 0 < y) (u v : Word t) :
    iid t z x y (u,v) ≠ 0 ↔ ones u ⊆ zeros v := by
  simp only [ones,zeros,subset_iff,mem_filter,mem_univ,true_and]
  constructor
  · intro h i hi
    by_contra! h'
    apply h
    apply prod_eq_zero (mem_univ i)
    simp [cell,hi,h']
  · intro h
    apply prod_ne_zero_iff.mpr
    intro i _
    specialize @h i
    cases hu : u i <;> cases hv : v i <;> simp_all [cell,hz.ne',hx.ne',hy.ne']

variable [NeZero n]

theorem support_cycle (hz : 0 < z) (hx : 0 < x) (hy : 0 < y)
    {L R : Fin n → Word t} {a b : Word t → ℝ}
    (h : ∀ i j, iid t z x y (L i,R j) * a (L i) * b (R j) ≠ 0 ↔ i = j ∨ i = j+1) :
    ∀ i j, ones (L i) ⊆ zeros (R j) ↔ i = j ∨ i = j+1 := by
  intro i j
  have hi := (h i i).mpr (Or.inl rfl)
  have hj := (h j j).mpr (Or.inl rfl)
  simp only [ne_eq,mul_eq_zero,not_or] at hi hj
  rw [← support hz hx hy,← h i j]
  simp [hi.1.2,hj.2]

theorem cover_free {S T : Fin n → Finset (Fin t)}
    (h : ∀ i j, S i ⊆ T j ↔ i = j ∨ i = j+1) (i j : Fin n) :
    S i ⊆ S j ∪ S (j+1) ↔ i = j ∨ i = j+1 := by
  refine ⟨fun hi => (h i j).mp (hi.trans (union_subset ((h j j).mpr (Or.inl rfl))
    ((h _ _).mpr (Or.inr rfl)))),?_⟩
  rintro (rfl|rfl)
  · exact subset_union_left
  · exact subset_union_right

theorem cycle_antichain (hn : 3 ≤ n) {S T : Fin n → Finset (Fin t)}
    (h : ∀ i j, S i ⊆ T j ↔ i = j ∨ i = j+1) {i j : Fin n} (hle : S i ⊆ S j) : i = j := by
  by_contra hne
  have h₁ := ((h i j).mp (hle.trans ((h j j).mpr (Or.inl rfl)))).resolve_left hne
  have hj := (sub_add_cancel j 1).symm
  have h₂ := ((h i (j-1)).mp (hle.trans ((h j _).mpr (Or.inr hj)))).resolve_right
    (fun he => hne (he.trans hj.symm))
  exact two_steps_ne hn j (by rw [← h₁,h₂,sub_add_cancel])

theorem sperner_bound (hn : 3 ≤ n) (hz : 0 < z) (hx : 0 < x) (hy : 0 < y)
    {L R : Fin n → Word t} {a b : Word t → ℝ}
    (h : ∀ i j, iid t z x y (L i,R j) * a (L i) * b (R j) ≠ 0 ↔ i = j ∨ i = j+1) :
    n ≤ t.choose (t/2) := by
  let S := ones ∘ L
  have hs : ∀ ⦃i j⦄, S i ⊆ S j → i = j := fun {_ _} => cycle_antichain hn (support_cycle hz hx hy h)
  have hinj : Function.Injective S := fun _ _ e => hs e.subset
  have hanti : IsAntichain (· ⊆ ·) (↑(univ.image S) : Set (Finset (Fin t))) := by
    intro A hA B hB hne hab
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    obtain ⟨j,_,rfl⟩ := mem_image.mp hB
    exact hne (congrArg S (hs hab))
  simpa only [card_image_of_injective _ hinj,card_univ,Fintype.card_fin] using hanti.sperner

theorem sperner_sixty_four (h : 64 ≤ t.choose (t/2)) : 8 ≤ t := by
  by_contra! ht
  exact (show ∀ i : Fin 8, i.val.choose (i.val/2) < 64 by decide) ⟨t,ht⟩ |>.not_ge h

end ATG.B.Cycle
