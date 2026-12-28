module

public import ATG.B.Transit

/-! Traversal from a lower bound satisfying a scalar recurrence. -/
@[expose] public section
noncomputable section
namespace ATG.B.Dense

open Finset
open scoped Classical

def options (B : F) : Finset F := B.powerset.filter fun A => 2 ≤ #A

def Recurs (L : ℕ) (gain : ℕ → ℕ → ℝ) : Prop :=
  ∀ d k (B : F), #B = d/L → 1 < gain d k → 0 < #B ∧ 2*#B ≤ k ∧ k+4*#B ≤ d ∧
    gain d k ≤ ∑ A ∈ options B, gain (d-#B) (k-#A)

def Family (U B : F) (i : Bool) (test : Region) (gain : ℕ → ℕ → ℝ) : Prop :=
  ∀ k, k+2*#B ≤ #U → ∃ X P, #X = k ∧ X ⊆ U ∧ X ∩ B = ∅ ∧
    Good U B i test k P ∧ Piece k (gain #U k) P X X

variable {B N U X T : F} {k L : ℕ} {i : Bool} {child : Region} {gain : ℕ → ℕ → ℝ}

theorem fallback (hx : #X = k) (hu : X ⊆ U) (hn : X ∩ N = ∅) (hl : gain #U k ≤ 1) :
    ∃ P, Good U B i (tint i N B child) k P ∧ Piece k (gain #U k) P X X := by
  refine ⟨top i N U k,fun _ _ h => top_good h,?_⟩
  have h : top i N U k (i,bit k,0,0) X := ⟨hu,.inl hx,rfl,rfl,hn⟩
  exact mono (single _ hx h) hl (fun _ _ h => h)

theorem build (hg : Recurs L gain) (hb : #B = #U/L) (hd : Disjoint B T)
    (hU : U = B ∪ T) (hn : N ⊆ T) (hb' : #N ≤ #B) (h : Family T N (!i) child gain) :
    Family U B i (tint i N B child) gain := by
  have hu : B ⊆ U := hU ▸ subset_union_left
  have ht : T ⊆ U := hU ▸ subset_union_right
  have hn' := hn.trans ht
  have he : #U = #B + #T := by rw [hU,card_union_of_disjoint hd]
  have hbn := Disjoint.mono_right hn hd
  have room : #(U \ (B ∪ N)) = #U-(#B+#N) := by
    rw [card_sdiff_of_subset (union_subset hu hn'),card_union_of_disjoint hbn]
  intro k hk
  obtain ⟨X,hx,hx'⟩ := exists_subset_card_eq (show k ≤ #(U \ (B ∪ N)) by omega)
  have dx := disjoint_left.mpr (show ∀ ⦃a⦄, a ∈ B ∪ N → a ∈ X → False from
    fun _ ha hb => (mem_sdiff.mp (hx hb)).2 ha)
  obtain ⟨db,dn⟩ := disjoint_union_left.mp dx
  have xu := hx.trans sdiff_subset
  have xn : X ∩ N = ∅ := disjoint_iff_inter_eq_empty.mp dn.symm
  have xb : X ∩ B = ∅ := disjoint_iff_inter_eq_empty.mp db.symm
  suffices ∃ P, Good U B i (tint i N B child) k P ∧ Piece k (gain #U k) P X X by
    obtain ⟨p,hp,hq⟩ := this
    exact ⟨X,p,hx',xu,xb,hp,hq⟩
  by_cases hl : gain #U k ≤ 1
  · exact fallback hx' xu xn hl
  obtain ⟨_,lo,up,rec'⟩ := hg #U k B hb (lt_of_not_ge hl)
  obtain ⟨C,hc,hc'⟩ := exists_subset_card_eq (show 2*#B ≤ #(U \ (B ∪ N)) by omega)
  have dc := disjoint_left.mpr (show ∀ ⦃a⦄, a ∈ B ∪ N → a ∈ C → False from
    fun _ ha hb => (mem_sdiff.mp (hc hb)).2 ha)
  obtain ⟨dbc,dnc⟩ := disjoint_union_left.mp dc
  obtain ⟨code,enc⟩ := encode hc'
  let G := portal i k U B N C code child
  let I := options B
  let cost := fun A : F => gain (#U-#B) (k-#A)
  have paths (A : F) (ha : A ∈ I) :
      ∃ Z, dock U B N A k Z ∧ Piece k (cost A) (G (3,A)) Z Z := by
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    have ab := mem_powerset.mp ha
    have asz := card_le_card ab
    obtain ⟨Y,Q,hy,hy',yn,hq,p⟩ := h (k-#A) (by omega)
    have day := Disjoint.mono ab hy' hd
    have dan := Disjoint.mono_left ab hbn
    have dby := Disjoint.mono_right hy' hd
    refine ⟨A ∪ Y,⟨by rw [card_union_of_disjoint day,hy]; omega,
      union_subset (ab.trans hu) (hy'.trans ht),?_,?_⟩,?_⟩
    · rw [union_inter_distrib_right,yn,disjoint_iff_inter_eq_empty.mp dan,union_empty]
    · rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp dby.symm,union_empty,
        inter_eq_left.mpr ab]
    have w := attach (A := A) p (fun m x h' => Disjoint.mono ab (hq m x h').1 hd)
    rw [show #A + (k-#A) = k by omega] at w
    apply mono w (by unfold cost; rw [show #U-#B = #T by omega])
    intro m x h'
    have hv := descend hd ab ha' (show #A ≤ k by omega) hq h'
    rw [← hU] at hv
    exact hv
  choose! Y hy hp using paths
  have empty : ∅ ∉ I := by simp [I,options]
  let H := fun A => if A ∈ I then Y A else X
  let V := fun A => A ∈ I ∨ A = ∅
  have dock' (A : F) (v : V A) : dock U B N A k (H A) := by
    rcases v with ha|rfl
    · simpa only [H,ite_eq_left ha] using hy A ha
    · simp only [H,ite_eq_right empty]
      exact ⟨hx',xu,xn,xb⟩
  have result : Piece k (∑ A ∈ I, cost A) (areas G (used I ∅ ∅)) (H ∅) (H ∅) := by
    apply tour (sorted enc) V H cost _ I _ (.inr rfl) (.inr rfl) empty empty
    · intro A D a d
      exact transit hu hn' (hc.trans sdiff_subset) hbn dbc dnc enc hc' lo (by omega)
        (dock' _ a) (dock' _ d)
    · intro A ha
      exact ⟨.inl ha,by simpa only [H,ite_eq_left ha] using hp A ha⟩
  simp only [H,ite_eq_right empty] at result
  exact ⟨_,portal_good _,mono result rec' (fun _ _ h => h)⟩

theorem traversal (hg : Recurs L gain) (U : F) (i : Bool) :
    ∃ B test, B ⊆ U ∧ #B = #U/L ∧ Family U B i test gain := by
  generalize e : #U = d
  induction d using Nat.strong_induction_on generalizing U i with
  | ind d ih =>
    by_cases hz : d/L = 0
    · refine ⟨∅,tint i ∅ ∅ (fun _ _ => False),empty_subset _,by simp [hz],?_⟩
      intro k hk
      obtain ⟨X,hx,hx'⟩ := exists_subset_card_eq (show k ≤ #U by omega)
      have hc : gain #U k ≤ 1 := by
        by_contra! h
        have := (hg #U k ∅ (by simp [e,hz]) h).1
        simp at this
      obtain ⟨P,hp,hq⟩ := fallback (i := i) (B := ∅) (child := fun _ _ => False)
        hx' hx (inter_empty X) hc
      exact ⟨X,P,hx',hx,inter_empty _,hp,hq⟩
    obtain ⟨B,hb,hb'⟩ := exists_subset_card_eq (show d/L ≤ #U by rw [e]; exact Nat.div_le_self _ _)
    have ht : #(U \ B) < d := by rw [card_sdiff_of_subset hb]; have := card_le_card hb; omega
    obtain ⟨N,t,hn,hn',h⟩ := ih _ ht (U \ B) (!i) rfl
    have hs : #N ≤ #B := by rw [hn',hb']; exact Nat.div_le_div_right ht.le
    exact ⟨B,_,hb,hb',build hg (by rw [e,hb']) disjoint_sdiff_self_left.symm
      (union_sdiff_of_subset hb).symm hn hs h⟩

end ATG.B.Dense
