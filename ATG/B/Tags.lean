module

public import ATG.B.Johnson
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.Group.Fin.Basic

/-! Deterministic binary tags in three disjoint blocks. -/
@[expose] public section
noncomputable section
namespace ATG.B.Tags

open Finset
open scoped Classical
variable {m n k r : ℕ}

def color (i : Fin n) : Fin 3 := if i.val+1 = n then 2 else ⟨i.val%2,by omega⟩

theorem proper [NeZero n] (hn : 3 ≤ n) (i : Fin n) : color i ≠ color (i+1) := by
  cases n with
  | zero => omega
  | succ n =>
    intro h
    replace h := congrArg Fin.val h
    simp only [color, Fin.val_add_one] at h
    have := Fin.val_last n
    split_ifs at h <;> simp only at h <;> omega

abbrev Bits (r : ℕ) := Fin 3 × Fin r × Bool

def tag (c : Fin 3) (f : Fin r → Bool) : Finset (Bits r) :=
  univ.image fun j => (c,j,f j)

theorem tag_mem {c d : Fin 3} {f : Fin r → Bool} {j : Fin r} {b : Bool} :
    (c,j,b) ∈ tag d f ↔ d = c ∧ f j = b := by
  simp [tag]

theorem tag_card (c : Fin 3) (f : Fin r → Bool) : #(tag c f) = r := by
  unfold tag
  rw [card_image_of_injective _ (by intro i j h; exact (Prod.mk.inj (Prod.mk.inj h).2).1)]
  simp

theorem tag_disjoint {c d : Fin 3} (h : c ≠ d) (f g : Fin r → Bool) :
    Disjoint (tag c f) (tag d g) := by
  rw [disjoint_left]
  rintro ⟨a,i,b⟩ hf hg
  exact h ((tag_mem.mp hf).1.trans (tag_mem.mp hg).1.symm)

theorem tag_union {a c d : Fin 3} {e f g : Fin r → Bool} (h : c ≠ d)
    (hs : tag a e ⊆ tag c f ∪ tag d g) : e=f ∨ e=g := by
  have hu (j) := mem_union.mp (hs (tag_mem.mpr ⟨rfl,rfl⟩ : (a,j,e j) ∈ tag a e))
  by_cases hac : c = a
  · left
    funext j
    exact (tag_mem.mp ((hu j).resolve_right
      (fun u => h (hac.trans (tag_mem.mp u).1.symm)))).2.symm
  · right
    funext j
    exact (tag_mem.mp ((hu j).resolve_left (fun u => hac (tag_mem.mp u).1))).2.symm

theorem residue [NeZero m] {A B U : Finset (Fin m)} (ha : A ⊆ U) (hb : B ⊆ U)
    (hc : #A = k) (hd : #B = k) (he : #U = k+1)
    (h : A.sum id = B.sum id) : A=B := by
  have aux {X : Finset (Fin m)} (hx : X ⊆ U) (hc' : #X = k) :
      ∃ a, a ∉ X ∧ insert a X = U := by
    obtain ⟨a,ha,ha'⟩ := exists_mem_notMem_of_card_lt_card (show #X < #U by omega)
    exact ⟨a,ha',eq_of_subset_of_card_le (insert_subset ha hx)
      (by rw [card_insert_of_notMem ha']; omega)⟩
  obtain ⟨a,ha,ha'⟩ := aux ha hc
  obtain ⟨b,hb,hb'⟩ := aux hb hd
  have ht := congrArg (fun V => Finset.sum V id) (ha'.trans hb'.symm)
  simp only [sum_insert ha,sum_insert hb,id_eq] at ht
  have heq : a = b := add_right_cancel ((congrArg (a+·) h).symm.trans ht)
  subst b
  rw [← erase_insert ha,← erase_insert hb,ha',hb']

theorem both {α β : Type} {A B : Finset α} {C D : Finset β} :
    A.disjSum C ⊆ B.disjSum D ↔ A ⊆ B ∧ C ⊆ D := by
  constructor
  · intro h
    exact ⟨fun a ha => by simpa using @h (.inl a) (by simpa),fun b hb =>
      by simpa using @h (.inr b) (by simpa)⟩
  · rintro ⟨h,g⟩ (a|b) <;> simp only [inl_mem_disjSum,inr_mem_disjSum]
    · exact fun ha => h ha
    · exact fun hb => g hb

theorem design [NeZero n] (hn : 3 ≤ n) (hk : 1 ≤ k) (hk' : k < m)
    (hchoose : n ≤ m.choose k) (hr : m ≤ 2^r) :
    Crown.Design n (m+6*r) (k+r) (m-k-1+4*r) := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨w,hw,hk,hplus⟩ := Johnson.cycle hn hk hk' hchoose
  obtain ⟨bits⟩ : Nonempty (Fin m ↪ (Fin r → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hr)
  let f := fun i => bits ((w i).sum id)
  let L := fun i => tag (color i) (f i)
  let E : (Fin m ⊕ Bits r) ≃ Fin (m+6*r) :=
    Fintype.equivFinOfCardEq (by simp [Bits]; ring)
  refine ⟨fun i => ((w i).disjSum (L i)).map E.toEmbedding,
    fun j => ((w j ∪ w (j+1)).disjSum (L j ∪ L (j+1))).map E.toEmbedding,?_,?_,?_⟩
  · intro i j
    rw [map_subset_map,both]
    constructor
    · rintro ⟨hmain,htag⟩
      rcases tag_union (proper hn j) htag with h|h
      · exact Or.inl (hw (residue hmain subset_union_left (hk i) (hk _) (hplus j) (bits.injective h)))
      · exact Or.inr (hw (residue hmain subset_union_right (hk i) (hk _) (hplus j) (bits.injective h)))
    · rintro (rfl|rfl)
      · exact ⟨subset_union_left,subset_union_left⟩
      · exact ⟨subset_union_right,subset_union_right⟩
  · intro i
    rw [card_map,card_disjSum,hk,tag_card]
  · intro j
    rw [card_map,card_disjSum,hplus,card_union_of_disjoint (tag_disjoint (proper hn j) _ _),
      tag_card,tag_card]
    omega

end ATG.B.Tags
