module

public import ATG.B.Segments

/-! Separating recursive visits by a one-bit test on their residual weight. -/
@[expose] public section
noncomputable section
namespace ATG.B.Dense

open Finset
open scoped Classical
variable {l : ℝ} {k : ℕ} {B T U A D X Y : F} {Q P : Region} {i : Bool}

def Good (U B : F) (i : Bool) (test : Region) (k : ℕ) (P : Region) : Prop :=
  ∀ m x, P m x → x ⊆ U ∧ (#x = k ∨ #x = k+1) ∧
      (m.1 ≠ i → 2 ≤ #(x ∩ B)) ∧ (test m x ↔ #x = k)

def extend (A : F) (Q : Region) : Region := fun m Z => ∃ x, Q m x ∧ Z = A ∪ x

theorem attach (w : Piece k l P X Y) (h : ∀ m x, P m x → Disjoint A x) :
    Piece (#A + k) l (extend A P) (A ∪ X) (A ∪ Y) := by
  obtain ⟨n,hl,m,v,w⟩ := w
  have ha (j) (hj : j < n) := h _ _ (w.atPt j hj).2
  have cancel (j) (hj : j < n) (z : F) (hs : A ∪ v j ⊆ A ∪ z) : v j ⊆ z := by
    intro x hx
    exact (mem_union.mp (hs (mem_union_right A hx))).resolve_left
      (fun h' => disjoint_left.mp (ha j hj) h' hx)
  refine ⟨n,hl,m,fun j => A ∪ v j,w.pos,by rw [w.start],by rw [w.stop],?_,?_,?_⟩
  · intro j hj
    exact ⟨by rw [card_union_of_disjoint (ha j hj),(w.atPt j hj).1],v j,(w.atPt j hj).2,rfl⟩
  · intro a ha' b hb he h'
    exact w.inj a ha' b hb he (Subset.antisymm (cancel _ ha' _ h'.subset) (cancel _ hb _ h'.symm.subset))
  · intro j hj
    have hs := w.step j hj
    split_ifs at hs ⊢
    · rw [← union_union_distrib_left]
      refine ⟨by rw [card_union_of_disjoint (h _ _ hs.2.1),hs.1,Nat.add_assoc],
        ⟨_,hs.2.1,rfl⟩,fun a ha' he hh => hs.2.2 a ha' he (cancel _ ha' _ hh)⟩
    · rw [hs]

def bit (j : ℕ) : Fin 2 := ⟨j%2, by omega⟩

def tint (i : Bool) (N B : F) (child : Region) : Region :=
  fun m x => if m.1 = i ∧ #(x ∩ N) < 2 then bit #x = m.2.1 else child m (x \ B)

def top (i : Bool) (N U : F) (k : ℕ) : Region :=
  fun m x => x ⊆ U ∧ (#x = k ∨ #x = k+1) ∧ m.1 = i ∧ m.2.1 = bit k ∧ x ∩ N = ∅

def below (i : Bool) (N B : F) (child : Region) (k : ℕ) (A : F) : Region :=
  fun m x => 2 ≤ #A ∧ x ∩ B = A ∧ (#x = k ∨ #x = k+1) ∧
    (m.1 = i → 2 ≤ #(x ∩ N)) ∧ (child m (x \ B) ↔ #x = k)

variable {N : F} {child : Region} {m : M} {x y : F}

theorem top_good (h : top i N U k m x) :
    x ⊆ U ∧ (#x = k ∨ #x = k+1) ∧ (m.1 ≠ i → 2 ≤ #(x ∩ B)) ∧
    (tint i N B child m x ↔ #x = k) := by
  obtain ⟨hu,hk,hi,hb,hn⟩ := h
  refine ⟨hu,hk,fun ne => (ne hi).elim,?_⟩
  rw [tint,ite_eq_left (by simp [hi,hn]),hb]
  simp only [bit,Fin.mk.injEq]
  omega

theorem below_good (hu : x ⊆ U) (h : below i N B child k A m x) :
    x ⊆ U ∧ (#x = k ∨ #x = k+1) ∧ (m.1 ≠ i → 2 ≤ #(x ∩ B)) ∧
    (tint i N B child m x ↔ #x = k) := by
  obtain ⟨ha,he,hk,hi,hc⟩ := h
  refine ⟨hu,hk,fun _ => he.symm ▸ ha,?_⟩
  rw [tint,ite_eq_right (by rintro ⟨h,h'⟩; exact (hi h).not_gt h')]
  exact hc

theorem descend (hd : Disjoint B T) (hb : A ⊆ B) (ha : 2 ≤ #A)
    (hk : #A ≤ k) (hw : Good T N (!i) child (k-#A) Q) (he : extend A Q m x) :
    x ⊆ B ∪ T ∧ below i N B child k A m x := by
  obtain ⟨z,hz,rfl⟩ := he
  obtain ⟨ht,hs,hi,hc⟩ := hw m z hz
  have hdz := Disjoint.mono_right ht hd
  have hz' : #(A ∪ z) = #A + #z := card_union_of_disjoint (Disjoint.mono_left hb hdz)
  have hnb := disjoint_left.mp hdz
  refine ⟨union_subset_union hb ht,ha,?_,by omega,?_,?_⟩
  · ext a
    simp only [mem_inter,mem_union]
    grind
  · intro he
    exact (hi (by simp [he])).trans (card_le_card (inter_subset_inter_right subset_union_right))
  · have hdiff : (A ∪ z) \ B = z := by
      ext a
      simp only [mem_sdiff,mem_union]
      grind
    rw [hdiff,hc]
    omega

theorem near (h : x ⊆ y) (hx : #x = k) (hy : #y = k ∨ #y = k+1) (B : F) :
    #(x ∩ B) ≤ #(y ∩ B) ∧ #(y ∩ B) ≤ #(x ∩ B)+1 := by
  have ha := card_le_card (inter_subset_inter_right h : x ∩ B ⊆ y ∩ B)
  have hb := card_le_card (sdiff_subset_sdiff h (Subset.refl B))
  have hx' := card_sdiff_add_card_inter x B
  have hy' := card_sdiff_add_card_inter y B
  omega

theorem separate (h : x ⊆ y) (hx : #x = k)
    (hu : below i N B child k A m x) (hv : below i N B child k D m y) : A = D := by
  obtain ⟨_,ha,_,_,hc⟩ := hu
  obtain ⟨_,hd,hy,_,hc'⟩ := hv
  have he : x ∩ B ⊆ y ∩ B := inter_subset_inter_right h
  by_contra ne
  have hlt := card_lt_card (show x ∩ B ⊂ y ∩ B from
    ⟨he,fun he' => ne (ha.symm.trans ((Subset.antisymm he he').trans hd))⟩)
  have hx' := card_sdiff_add_card_inter x B
  have hy' := card_sdiff_add_card_inter y B
  have hsub := sdiff_subset_sdiff h (Subset.refl B)
  have := card_le_card hsub
  have he' := eq_of_subset_of_card_le hsub (by omega)
  rw [he',hc'] at hc
  omega

theorem distinct (h : x ⊆ y) (hx : #x = k)
    (hu : top i N U k m x) (hv : below i N B child k A m y) : False := by
  have h' := hv.2.2.2.1 hu.2.2.1
  have he := (near h hx hv.2.2.1 N).2
  rw [hu.2.2.2.2,card_empty] at he
  omega

theorem reverse_distinct (h : x ⊆ y)
    (hu : below i N B child k A m x) (hv : top i N U k m y) : False := by
  have h' := hu.2.2.2.1 hv.2.2.1
  have he := card_le_card (inter_subset_inter_right h : x ∩ N ⊆ y ∩ N)
  rw [hv.2.2.2.2,card_empty] at he
  omega

end ATG.B.Dense
