module

public import ATG.B.Dense

/-! Paths of marked sets. A region records vertices and single-marker edge unions. -/
@[expose] public section
noncomputable section
namespace ATG.B.Dense

open Finset
open scoped Classical

abbrev F := Finset ℕ
abbrev M := Bool × Fin 2 × Fin 3 × Fin 2
abbrev Region := M → F → Prop

structure Walk (k n : ℕ) (P : Region) (X Y : F) (m : ℕ → M) (v : ℕ → F) : Prop where
  pos : 0 < n
  start : v 0 = X
  stop : v (n-1) = Y
  atPt : ∀ i < n, #(v i) = k ∧ P (m i) (v i)
  inj : ∀ i < n, ∀ j < n, m i = m j → v i = v j → i = j
  step : ∀ i, i+1 < n → if m i = m (i+1) then
    #(v i ∪ v (i+1)) = k+1 ∧ P (m i) (v i ∪ v (i+1)) ∧
      ∀ j < n, m j = m i → v j ⊆ v i ∪ v (i+1) → j = i ∨ j = i+1
    else v i = v (i+1)

def Piece (k : ℕ) (l : ℝ) (P : Region) (X Y : F) : Prop :=
  ∃ n : ℕ, l ≤ n ∧ ∃ m v, Walk k n P X Y m v

def Avoid (k : ℕ) (P Q : Region) : Prop :=
  ∀ m x y, P m x → Q m y → #x = k → x ⊆ y → False

variable {P Q R : Region} {X Y Z U A : F} {k n : ℕ} {l r : ℝ}

theorem mono (w : Piece k l P X Y) (hl : r ≤ l) (h : ∀ m x, P m x → Q m x) :
    Piece k r Q X Y := by
  obtain ⟨n,hn,m,v,w⟩ := w
  refine ⟨n,hl.trans hn,m,v,w.pos,w.start,w.stop,?_,w.inj,?_⟩
  · exact fun i hi => ⟨(w.atPt i hi).1,h _ _ (w.atPt i hi).2⟩
  intro i hi
  have hw := w.step i hi
  split_ifs at hw ⊢
  · exact ⟨hw.1,h _ _ hw.2.1,hw.2.2⟩
  · exact hw

theorem glue (u : Piece k l P X Y) (w : Piece k r Q Y Z)
    (a : Avoid k P Q) (b : Avoid k Q P)
    (h : ∀ m x, P m x ∨ Q m x → R m x) : Piece k (l+r) R X Z := by
  obtain ⟨n,hn,f,v,u⟩ := u
  obtain ⟨d,hd,g,z,w⟩ := w
  have hn' := u.pos
  have hd' := w.pos
  have dis (i j) (hi : i < n) (hj : j < d) (he : f i = g j) (hx : v i = z j) : False :=
    a _ _ _ (u.atPt i hi).2 (he.symm ▸ (w.atPt j hj).2) (u.atPt i hi).1 hx.subset
  refine ⟨n+d,by push_cast; linarith,fun i => if i < n then f i else g (i-n),
    fun i => if i < n then v i else z (i-n),by omega,by simpa [hn'] using u.start,
    by rw [ite_eq_right (by omega),show n+d-1-n = d-1 by omega,w.stop],?_,?_,?_⟩
  · intro i hi
    split
    · exact ⟨(u.atPt i ‹_›).1,h _ _ (.inl (u.atPt i ‹_›).2)⟩
    · exact ⟨(w.atPt _ (by omega)).1,h _ _ (.inr (w.atPt _ (by omega)).2)⟩
  · intro i hi j hj he hx
    split_ifs at he hx
    · exact u.inj i (by omega) j (by omega) he hx
    · exact (dis _ _ (by omega) (by omega) he hx).elim
    · exact (dis _ _ (by omega) (by omega) he.symm hx.symm).elim
    · have := w.inj _ (by omega) _ (by omega) he hx
      omega
  · intro i hi
    by_cases ht : i+1 < n
    · simp only [ite_eq_left ht,ite_eq_left (show i < n by omega)]
      have hs := u.step i ht
      split_ifs at hs ⊢
      · refine ⟨hs.1,h _ _ (.inl hs.2.1),?_⟩
        intro j hj he hx
        split_ifs at he hx
        · exact hs.2.2 j ‹_› he hx
        · exact (b _ _ _ (w.atPt _ (by omega)).2 (he.symm ▸ hs.2.1)
            (w.atPt _ (by omega)).1 hx).elim
      · exact hs
    by_cases he : i+1 = n
    · simp only [ite_eq_left (show i < n by omega),ite_eq_right ht,show i+1-n = 0 by omega]
      have hy : v i = z 0 := by rw [show i = n-1 by omega,u.stop,w.start]
      rw [ite_eq_right (fun e => dis _ _ (by omega) hd' e hy)]
      exact hy
    simp only [ite_eq_right (show ¬i < n by omega),ite_eq_right ht,show i+1-n = i-n+1 by omega]
    have hs := w.step (i-n) (by omega)
    split_ifs at hs ⊢
    · refine ⟨hs.1,h _ _ (.inr hs.2.1),?_⟩
      intro j hj hm hx
      split_ifs at hm hx
      · exact (a _ _ _ (u.atPt _ ‹_›).2 (hm.symm ▸ hs.2.1) (u.atPt _ ‹_›).1 hx).elim
      · have := hs.2.2 _ (by omega) hm hx
        omega
    · exact hs

theorem single (m : M) (hx : #X = k) (hp : P m X) : Piece k 1 P X X := by
  exact ⟨1,by simp,fun _ => m,fun _ => X,by decide,rfl,rfl,fun _ _ => ⟨hx,hp⟩,
    fun _ _ _ _ _ _ => by omega,fun _ _ => by omega⟩

theorem trace (m : M) (hx : #X = k) (hy : #Y = k)
    (hp : ∀ Z, X ∩ Y ⊆ Z → Z ⊆ X ∪ Y → #Z = k ∨ #Z = k+1 → P m Z) :
    Piece k 0 P X Y := by
  generalize e : #(X \ Y) = n
  induction n using Nat.strong_induction_on generalizing X P with
  | ind n ih =>
    by_cases hxy : X = Y
    · subst Y
      exact mono (single m hx (hp X inter_subset_left subset_union_left (.inl hx)))
        zero_le_one (fun _ _ h => h)
    obtain ⟨a,ha,ha'⟩ := not_subset.mp (show ¬X ⊆ Y from
      fun s => hxy (eq_of_subset_of_card_le s (by omega)))
    obtain ⟨b,hb,hb'⟩ := not_subset.mp (show ¬Y ⊆ X from
      fun s => hxy (eq_of_subset_of_card_le s (by omega)).symm)
    let W := insert b (X.erase a)
    have hw : #W = k := by
      have hp' := card_pos.mpr (show X.Nonempty from ⟨a,ha⟩)
      unfold W
      rw [card_insert_of_notMem (fun h => hb' (mem_erase.mp h).2),
        card_erase_of_mem ha]; omega
    have hw' : #(W \ Y) < n := by
      rw [← e]
      apply card_lt_card
      constructor
      · intro i hi
        simp only [W,mem_sdiff,mem_insert,mem_erase] at hi ⊢
        grind
      · intro h
        have := h (mem_sdiff.mpr ⟨ha,ha'⟩)
        simp [W] at this
        grind
    have hxw : X ∪ W = insert b X := by ext; simp [W]; grind
    have hlo : X ∩ Y ⊆ W ∩ Y := by intro i hi; simp [W] at hi ⊢; grind
    have hhi : W ∪ Y ⊆ X ∪ Y := by intro i hi; simp [W] at hi ⊢; grind
    let Q : Region := fun c V => c = m ∧ W ∩ Y ⊆ V ∧ V ⊆ W ∪ Y ∧ (#V = k ∨ #V = k+1)
    obtain ⟨d,_,f,v,w⟩ := ih _ hw' (P := Q) hw (fun _ l u s => ⟨rfl,l,u,s⟩) rfl
    have hv (i) (hi : i < d) : f i = m ∧ b ∈ v i ∧ a ∉ v i ∧ P (f i) (v i) := by
      obtain ⟨_,hf,l,u,s⟩ := w.atPt i hi
      refine ⟨hf,l (by simp [W,hb]),fun h => ?_,hf.symm ▸ hp _ (hlo.trans l) (u.trans hhi) s⟩
      have := u h
      simp [W,ha'] at this
      grind
    have dpos := w.pos
    refine ⟨d+1,by positivity,fun _ => m,fun i => if i=0 then X else v (i-1),
      by omega,by simp,by simp only [Nat.add_sub_cancel,ite_eq_right dpos.ne']; exact w.stop,?_,?_,?_⟩
    · intro i hi
      split
      · exact ⟨hx,hp X inter_subset_left subset_union_left (.inl hx)⟩
      · exact ⟨(w.atPt _ (by omega)).1,by
          simpa only [(hv (i-1) (by omega)).1] using (hv (i-1) (by omega)).2.2.2⟩
    · intro i hi j hj _ e'
      split_ifs at e'
      · omega
      · exact ((hv (j-1) (by omega)).2.2.1 (e' ▸ ha)).elim
      · exact ((hv (i-1) (by omega)).2.2.1 (e' ▸ ha)).elim
      · have := w.inj (i-1) (by omega) (j-1) (by omega)
          ((hv _ (by omega)).1.trans (hv _ (by omega)).1.symm) e'
        omega
    · intro i hi
      rw [ite_eq_left rfl]
      by_cases hi' : i = 0
      · subst i
        simp only [ite_eq_left,ite_eq_right (show ¬0+1=0 by decide),
          Nat.add_sub_cancel,w.start,hxw]
        have hc : #(insert b X) = k+1 := by rw [card_insert_of_notMem hb',hx]
        refine ⟨hc,hp _ (inter_subset_left.trans (subset_insert _ _))
          (insert_subset (mem_union_right _ hb) subset_union_left) (.inr hc),?_⟩
        intro j hj _ h
        split at h
        · exact .inl ‹_›
        right
        have hvw : v (j-1) = W := by
          refine eq_of_subset_of_card_le ?_ (by rw [(w.atPt _ (by omega)).1,hw])
          intro c hc
          rcases mem_insert.mp (h hc) with rfl|hc'
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => (hv (j-1) (by omega)).2.2.1
              (e ▸ hc),hc'⟩)
        have := w.inj (j-1) (by omega) 0 dpos
          ((hv _ (by omega)).1.trans (hv _ dpos).1.symm) (hvw.trans w.start.symm)
        omega
      simp only [ite_eq_right hi',ite_eq_right (Nat.succ_ne_zero i),Nat.add_sub_cancel]
      have hs := w.step (i-1) (by omega)
      rw [show i-1+1=i by omega,ite_eq_left ((hv _ (by omega)).1.trans (hv _ (by omega)).1.symm)] at hs
      obtain ⟨hc,⟨_,l,u,s⟩,hh⟩ := hs
      refine ⟨hc,hp _ (hlo.trans l) (u.trans hhi) s,?_⟩
      intro j hj _ h
      split at h
      · rcases mem_union.mp (h ha) with h|h
        · exact ((hv (i-1) (by omega)).2.2.1 h).elim
        · exact ((hv i (by omega)).2.2.1 h).elim
      · have := hh (j-1) (by omega) ((hv _ (by omega)).1.trans (hv _ (by omega)).1.symm) h
        omega

end ATG.B.Dense
