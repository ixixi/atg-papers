module

public import ATG.B.Itinerary

/-! Private codes for transitions. The same coordinates are free inside each child. -/
@[expose] public section
noncomputable section
namespace ATG.B.Dense

open Finset
open scoped Classical
variable {B N U C X Y T : F} {k : ℕ} {i : Bool} {child : Region} {code : F → F}

def portal (i : Bool) (k : ℕ) (U B N C : F) (code : F → F) (child : Region)
    (j : Slot) : Region := fun m x =>
  if j.1 = 3 then x ⊆ U ∧ below i N B child k j.2 m x
  else top i N U k m x ∧ m.2.2.1.val = j.1.val ∧ j.2 ⊆ B ∧
    (if j.1 = 1 then x ∩ C = code j.2 else x ∩ B = j.2 ∧ m.2.2.2 = bit #j.2)

def Label (B C : F) (code : F → F) : Prop :=
  (∀ A ⊆ B, code A ⊆ C ∧ #(code A) = #B) ∧
  (∀ A ⊆ B, ∀ D ⊆ B, code A = code D → A = D)

theorem encode (h : #C = 2 * #B) : ∃ code, Label B C code := by
  have hh (b : ℕ) : 2^b ≤ (2*b).choose b := by
    induction b with
    | zero => decide
    | succ b ih =>
      have := Nat.choose_le_choose b (show 2*b ≤ 2*b+1 by omega)
      rw [pow_succ,show 2*b.succ=2*b+1+1 by omega,Nat.choose_succ_succ',Nat.choose_symm_half]
      omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥(B.powerset) ≤ Fintype.card ↥(C.powersetCard #B) by
      simpa [h] using hh #B)
  refine ⟨fun A => if h : A ∈ B.powerset then (f ⟨A,h⟩).val else ∅,?_,?_⟩
  · intro A ha
    simp only [dite_eq_left (mem_powerset.mpr ha)]
    exact mem_powersetCard.mp (f _).property
  · intro A ha D hd e
    simp only [dite_eq_left (mem_powerset.mpr ha),dite_eq_left (mem_powerset.mpr hd)] at e
    exact congrArg Subtype.val (f.injective (Subtype.ext e))

theorem portal_good (f : Slot → Prop) :
    Good U B i (tint i N B child) k (areas (portal i k U B N C code child) f) := by
  rintro m x ⟨j,_,h⟩
  unfold portal at h
  split at h
  · exact below_good h.1 h.2
  · exact top_good h.1

theorem sorted (hc : Label B C code) : Sorted k (portal i k U B N C code child) := by
  rintro ⟨j,A⟩ ⟨r,D⟩ m x y p q hx h
  simp only [portal] at p q
  split_ifs at p q
  all_goals try exact (distinct h hx p.1 q.2).elim
  all_goals try exact (reverse_distinct h p.2 q.1).elim
  · rw [separate h hx p.2 q.2,show j=r by omega]
  all_goals
    obtain ⟨px,ej,ha,u⟩ := p
    obtain ⟨qy,er,hd,v⟩ := q
    have e : j = r := Fin.ext (ej.symm.trans er)
    subst r
  all_goals try contradiction
  · have hs : x ∩ C ⊆ y ∩ C := inter_subset_inter_right h
    rw [u,v] at hs
    rw [hc.2 _ ha _ hd (eq_of_subset_of_card_le hs (by rw [(hc.1 _ ha).2,(hc.1 _ hd).2]))]
    grind
  · have h' := near h hx qy.2.1 B
    have hs : x ∩ B ⊆ y ∩ B := inter_subset_inter_right h
    rw [u.1,v.1] at hs h'
    have e' := congrArg Fin.val (u.2.symm.trans v.2)
    simp only [bit] at e'
    rw [eq_of_subset_of_card_le hs (by omega)]

def dock (U B N A : F) (k : ℕ) (X : F) : Prop :=
  #X = k ∧ X ⊆ U ∧ X ∩ N = ∅ ∧ X ∩ B = A

theorem transit (hU : B ⊆ U) (hN : N ⊆ U) (hC : C ⊆ U)
    (hB : Disjoint B N) (hD : Disjoint B C) (hE : Disjoint N C)
    (hc : Label B C code) (hc' : #C = 2*#B)
    (hx : 2*#B ≤ k) (hy : k+3*#B+#N ≤ #U) {A D : F}
    (hx' : dock U B N A k X) (hy' : dock U B N D k Y) :
    Piece k 0 (areas (portal i k U B N C code child) (link A D)) X Y := by
  have ha : A ⊆ B := hx'.2.2.2 ▸ inter_subset_right
  have hd : D ⊆ B := hy'.2.2.2 ▸ inter_subset_right
  have bridge (K : F) (hk : K ⊆ B) : ∃ Z, dock U B N K k Z ∧ Z ∩ C = code A := by
    have hl := card_le_card hk
    obtain ⟨e,e'⟩ := hc.1 _ ha
    have hg : k-#K-#B ≤ #(U \ (B ∪ N ∪ C)) := by
      rw [card_sdiff_of_subset (union_subset (union_subset hU hN) hC)]
      have := card_union_le B N
      have := card_union_le (B ∪ N) C
      omega
    obtain ⟨Z,hz,hz'⟩ := exists_subset_card_eq hg
    have hzc : Disjoint (K ∪ code A) Z := by
      rw [disjoint_left]
      intro a hu hv
      exact (mem_sdiff.mp (hz hv)).2 ((union_subset_union
        (hk.trans subset_union_left) e) hu)
    have hkd := Disjoint.mono hk e hD
    refine ⟨K ∪ code A ∪ Z,⟨?_,?_,?_,?_⟩,?_⟩
    · rw [card_union_of_disjoint hzc,card_union_of_disjoint hkd]
      omega
    · exact union_subset (union_subset (hk.trans hU) (e.trans hC)) (hz.trans sdiff_subset)
    all_goals
      rw [disjoint_left] at hB hD hE
      ext a
      have hz'' (p : a ∈ Z) := (mem_sdiff.mp (hz p)).2
      simp only [mem_union,mem_inter,notMem_empty] at *
      grind
  obtain ⟨J,hj,ej⟩ := bridge A ha
  obtain ⟨K,hk,ek⟩ := bridge D hd
  have body {B L V W : F} (v : dock U B N L k V) (w : dock U B N L k W)
      {Z : F} (u : V ∩ W ⊆ Z) (t : Z ⊆ V ∪ W) : Z ∩ B = L := by
    obtain ⟨_,_,_,a⟩ := v
    obtain ⟨_,_,_,b⟩ := w
    ext x
    have h₁ := Finset.ext_iff.mp a x
    have h₂ := Finset.ext_iff.mp b x
    simp only [mem_inter] at h₁ h₂ ⊢
    grind
  have top' {L L' V W : F} (v : dock U B N L k V) (w : dock U B N L' k W)
      {Z : F} (t : Z ⊆ V ∪ W) (s : #Z = k ∨ #Z = k+1) (a : Fin 3) (b : Fin 2) :
      top i N U k (i,bit k,a,b) Z := by
    refine ⟨t.trans (union_subset v.2.1 w.2.1),s,rfl,rfl,?_⟩
    have e : Z ∩ N ⊆ (V ∪ W) ∩ N := inter_subset_inter_right t
    rw [union_inter_distrib_right,v.2.2.1,w.2.2.1,union_empty] at e
    exact Subset.antisymm e (empty_subset _)
  apply connect (A := A) (D := D) (Y := J) (Z := K) (sorted hc)
  · apply trace (i,bit k,0,bit #A) hx'.1 hj.1
    exact fun _ u t s => ⟨top' hx' hj t s _ _,rfl,ha,body hx' hj u t,rfl⟩
  · apply trace (i,bit k,1,0) hj.1 hk.1
    intro Z u t s
    have p : dock U C N (code A) k J := ⟨hj.1,hj.2.1,hj.2.2.1,ej⟩
    have q : dock U C N (code A) k K := ⟨hk.1,hk.2.1,hk.2.2.1,ek⟩
    exact ⟨top' hj hk t s _ _,rfl,ha,body p q u t⟩
  · apply trace (i,bit k,2,bit #D) hk.1 hy'.1
    exact fun _ u t s => ⟨top' hk hy' t s _ _,rfl,hd,body hk hy' u t,rfl⟩

end ATG.B.Dense
