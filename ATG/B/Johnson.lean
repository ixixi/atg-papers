module

public import ATG.B.Crown

/-! Prescribed-length simple paths between adjacent vertices of a Johnson graph. -/
@[expose] public section
noncomputable section
namespace ATG.B.Johnson

open Finset
open scoped Classical

variable {α : Type} [DecidableEq α] {U A B X Y : Finset α} {k n m : ℕ}
  {u v : ℕ → Finset α}

structure Path (U : Finset α) (k n : ℕ) (A B : Finset α) (u : ℕ → Finset α) : Prop where
  pos : 0 < n
  first : u 0 = A
  last : u (n-1) = B
  part : ∀ i < n, u i ⊆ U
  size : ∀ i < n, #(u i) = k
  inj : ∀ i < n, ∀ j < n, u i = u j → i = j
  step : ∀ i, i+1 < n → #(u i ∪ u (i+1)) ≤ k+1

theorem complete (hn : 2 ≤ n) (hn' : n ≤ (#U).choose k)
    (ha : A ⊆ U) (hb : B ⊆ U) (hA : #A = k) (hB : #B = k) (hne : A ≠ B)
    (hc : k = 1 ∨ #U = k+1) : ∃ u, Path U k n A B u := by
  let V := ((U.powersetCard k).erase A).erase B
  have hv : n-2 ≤ #V := by
    unfold V
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,mem_powersetCard.mpr ⟨hb,hB⟩⟩),
      card_erase_of_mem (mem_powersetCard.mpr ⟨ha,hA⟩),card_powersetCard]
    omega
  obtain ⟨W,hw,hw'⟩ := exists_subset_card_eq hv
  let f := (Fintype.equivFinOfCardEq (α := ↥W) (by rw [Fintype.card_coe,hw'] :
      Fintype.card ↥W = n-2)).symm
  let p := fun i : ℕ => if i = 0 then A else if h : i-1 < n-2 then (f ⟨i-1,h⟩).val else B
  have hf (i : Fin (n-2)) := mem_erase.mp (hw (f i).property)
  have hs (i : ℕ) : p i ⊆ U ∧ #(p i) = k := by
    unfold p
    split
    · exact ⟨ha,hA⟩
    split
    · exact mem_powersetCard.mp (mem_erase.mp (hf _).2).2
    · exact ⟨hb,hB⟩
  refine ⟨p,by omega,by simp [p],by simp [p,show n-1 ≠ 0 by omega,
    show ¬ n-1-1 < n-2 by omega],fun i _ => (hs i).1,fun i _ => (hs i).2,?_,?_⟩
  · intro i hi j hj he
    unfold p at he
    split at he
    · split at he
      · omega
      split at he
      · exact ((mem_erase.mp (hf _).2).1 he.symm).elim
      · exact (hne he).elim
    split at he
    · split at he
      · exact ((mem_erase.mp (hf _).2).1 he).elim
      split at he
      · have he' := f.injective (Subtype.ext he)
        have := congrArg Fin.val he'
        dsimp only at this
        omega
      · exact ((hf _).1 he).elim
    split at he
    · exact (hne he.symm).elim
    split at he
    · exact ((hf _).1 he.symm).elim
    · omega
  · intro i _
    rcases hc with h|h
    · apply (card_union_le _ _).trans
      rw [(hs _).2,(hs _).2,h]
    · exact (card_le_card (union_subset (hs i).1 (hs (i+1)).1)).trans h.le

theorem lift {c : α} (h : Path (U.erase c) k n A B u) (hc : c ∈ U) :
    Path U (k+1) n (insert c A) (insert c B) (fun i => insert c (u i)) := by
  have hn (i : ℕ) (hi : i < n) := (subset_erase.mp (h.part i hi)).2
  refine ⟨h.pos,congrArg _ h.first,congrArg _ h.last,?_,?_,?_,?_⟩
  · intro i hi
    exact insert_subset hc (subset_erase.mp (h.part i hi)).1
  · intro i hi
    rw [card_insert_of_notMem (hn i hi),h.size i hi]
  · intro i hi j hj he
    apply h.inj i hi j hj
    simpa only [erase_insert (hn i hi),erase_insert (hn j hj)] using congrArg (fun s => erase s c) he
  · intro i hi
    rw [insert_union,union_insert,insert_idem]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right (h.step i hi) 1)

theorem join (hu : Path U k n A X u) (hv : Path U k m Y B v)
    (h : #(X ∪ Y) ≤ k+1) (hd : ∀ i < n, ∀ j < m, u i ≠ v j) :
    ∃ w, Path U k (n+m) A B w := by
  have hn := hu.pos
  have hm := hv.pos
  let w := fun i => if i < n then u i else v (i-n)
  refine ⟨w,by omega,by simpa [w,hn] using hu.first,?_,?_,?_,?_,?_⟩
  · unfold w
    rw [ite_eq_right (by omega),show n+m-1-n = m-1 by omega,hv.last]
  · intro i hi
    unfold w
    split
    · exact hu.part i ‹_›
    · exact hv.part _ (by omega)
  · intro i hi
    unfold w
    split
    · exact hu.size i ‹_›
    · exact hv.size _ (by omega)
  · intro i hi j hj e
    unfold w at e
    split at e <;> split at e
    · exact hu.inj i (by omega) j (by omega) e
    · exact (hd i (by omega) (j-n) (by omega) e).elim
    · exact (hd j (by omega) (i-n) (by omega) e.symm).elim
    · have := hv.inj (i-n) (by omega) (j-n) (by omega) e
      omega
  · intro i hi
    unfold w
    by_cases hsmall : i+1 < n
    · rw [ite_eq_left (by omega),ite_eq_left hsmall]
      exact hu.step i hsmall
    by_cases he : i+1 = n
    · rw [ite_eq_left (by omega),he,ite_eq_right (lt_irrefl _),Nat.sub_self,hv.first]
      rw [show i = n-1 by omega,hu.last]
      exact h
    rw [ite_eq_right (by omega),ite_eq_right (by omega),show i+1-n = i-n+1 by omega]
    exact hv.step (i-n) (by omega)

theorem plus_one (hA : #A = k) (hB : #B = k) (hne : A ≠ B) : k < #(A ∪ B) := by
  by_contra! h
  have ha := eq_of_subset_of_card_le (subset_union_left : A ⊆ A ∪ B) (by omega)
  have hb := eq_of_subset_of_card_le (subset_union_right : B ⊆ A ∪ B) (by omega)
  exact hne (ha.trans hb.symm)

theorem split_size {l r : ℕ} (hl : 2 ≤ l) (hr : 2 ≤ r) (hn : l < n) (hn' : r < n)
    (hm : n ≤ l+r) (h4 : 4 ≤ n) : ∃ i j, 2 ≤ i ∧ i ≤ l ∧ 2 ≤ j ∧ j ≤ r ∧ n=i+j := by
  by_cases h : n = 3
  · subst n
    omega
  exact ⟨max 2 (n-r),n-max 2 (n-r),by omega⟩

theorem capacity {l k : ℕ} (hl : 3 ≤ l) (hk : 1 ≤ k) (hk' : k < l) : 3 ≤ l.choose k := by
  by_cases h : k = 1
  · simp [h,hl]
  have hc := Nat.choose_le_choose k (show k+1 ≤ l by omega)
  rw [Nat.choose_succ_self_right] at hc
  omega

theorem route (hn : 2 ≤ n) (hn' : n ≤ (#U).choose k)
    (ha : A ⊆ U) (hb : B ⊆ U) (hA : #A = k) (hB : #B = k) (hne : A ≠ B)
    (hab : #(A ∪ B) ≤ k+1) : ∃ u, Path U k n A B u := by
  generalize he : #U = l at *
  induction l generalizing U A B n k with
  | zero =>
    have := card_le_card (union_subset ha hb)
    have := plus_one hA hB hne
    omega
  | succ l ih =>
    have hu := card_le_card (union_subset ha hb)
    have hlt := plus_one hA hB hne
    by_cases hc : k = 1 ∨ #U = k+1
    · exact complete hn (he.symm ▸ hn') ha hb hA hB hne hc
    obtain ⟨c,hc⟩ := card_pos.mp (show 0 < #(A ∩ B) by
      have := card_union_add_card_inter A B
      omega)
    obtain ⟨ca,cb⟩ := mem_inter.mp hc
    obtain ⟨d,hd,hd'⟩ := exists_mem_notMem_of_card_lt_card (show #(A ∪ B) < #U by omega)
    simp only [mem_union,not_or] at hd'
    have hex : ∃ a, a ∈ A ∧ a ∉ B := by
      by_contra! h
      exact hne (eq_of_subset_of_card_le (fun _ hi => h _ hi) (by omega))
    obtain ⟨a,haa,hab'⟩ := hex
    have hac : a ≠ c := by rintro rfl; contradiction
    have had : a ≠ d := by rintro rfl; exact hd'.1 haa
    have ht (v) (hv : v ∈ U) : #(U.erase v) = l := by rw [card_erase_of_mem hv,he]; omega
    have hk : 0 < k := by have := card_pos.mpr ⟨a,haa⟩; omega
    have heq : k-1+1 = k := by omega
    by_cases h0 : n ≤ l.choose k
    · obtain ⟨u,p⟩ := ih hn (subset_erase.mpr ⟨ha,hd'.1⟩) (subset_erase.mpr ⟨hb,hd'.2⟩)
        hA hB hne hab (ht d hd) h0
      exact ⟨u,{p with part := fun i hi => (p.part i hi).trans (erase_subset _ _)}⟩
    have herase {D : Finset α} (h : #D = k) {x} (hx : x ∈ D) : #(D.erase x) = k-1 := by
      rw [card_erase_of_mem hx,h]
    by_cases h1 : n ≤ l.choose (k-1)
    · have he' : A.erase c ≠ B.erase c := by
        intro h
        exact hne (by rw [← insert_erase ca,h,insert_erase cb])
      have hab'' : #(A.erase c ∪ B.erase c) ≤ k-1+1 := by
        rw [← erase_union_distrib,card_erase_of_mem (mem_union_left _ ca)]
        omega
      obtain ⟨u,p⟩ := ih hn (erase_subset_erase c ha) (erase_subset_erase c hb)
        (herase hA ca) (herase hB cb) he' hab'' (ht c (ha ca)) h1
      have := lift p (ha ca)
      rw [insert_erase ca,insert_erase cb,heq] at this
      exact ⟨_,this⟩
    have hL : 3 ≤ l.choose (k-1) := by
      exact capacity (by omega) (by omega) (by omega)
    have hR : 3 ≤ l.choose k := by
      exact capacity (by omega) (by omega) (by omega)
    have hsum : n ≤ l.choose (k-1) + l.choose k := by
      have := Nat.choose_succ_succ' l (k-1)
      rw [heq] at this
      exact this ▸ hn'
    obtain ⟨i,j,hi,hi',hj,hj',rfl⟩ := split_size (l := l.choose (k-1)) (r := l.choose k)
      (by omega) (by omega) (by omega) (by omega) hsum (by omega)
    let x := A.erase a
    let y := insert d (x.erase c)
    let z := insert d (B.erase c)
    have hx : #x = k-1 := herase hA haa
    have hx' : x ⊆ U.erase a := erase_subset_erase a ha
    have hcx : c ∈ x := mem_erase.mpr ⟨hac.symm,ca⟩
    have hdx : d ∉ x := fun hm => hd'.1 (mem_erase.mp hm).2
    have hdU := mem_erase.mpr ⟨had.symm,hd⟩
    have hy : #y = k-1 := by
      unfold y
      rw [card_insert_of_notMem (fun hm => hdx (mem_erase.mp hm).2),card_erase_of_mem hcx]
      omega
    have hz : #z = k := by
      unfold z
      rw [card_insert_of_notMem (fun hm => hd'.2 (mem_erase.mp hm).2),herase hB cb,heq]
    have hr {D : Finset α} : #(D ∪ insert d (D.erase c)) ≤ #D+1 := by
      apply le_trans _ (card_insert_le d D)
      apply card_le_card
      exact union_subset (subset_insert _ _) (insert_subset (mem_insert_self _ _)
        ((erase_subset _ _).trans (subset_insert _ _)))
    have hxy : x ≠ y := fun e => hdx (e.symm ▸ (mem_insert_self d _ : d ∈ y))
    have hzb : z ≠ B := fun e => hd'.2 (e ▸ (mem_insert_self d _ : d ∈ z))
    obtain ⟨u,pu⟩ := ih hi hx' (insert_subset hdU ((erase_subset _ _).trans hx'))
      hx hy hxy (by rw [← hx]; exact hr) (ht a (ha haa)) hi'
    have hb' := subset_erase.mpr ⟨hb,hab'⟩
    obtain ⟨v,pv⟩ := ih hj (insert_subset hdU ((erase_subset _ _).trans hb')) hb'
      hz hB hzb (by rw [union_comm,← hB]; exact hr) (ht a (ha haa)) hj'
    have pu' := lift pu (ha haa)
    unfold x at pu'
    rw [insert_erase haa,heq] at pu'
    have pv' : Path U k j z B v :=
      {pv with part := fun i hi => (pv.part i hi).trans (erase_subset _ _)}
    refine join pu' pv' ?_ ?_
    · have hh : insert a y ∪ z ⊆ insert d ((A ∪ B).erase c) := by
        intro r h
        simp only [y,x,z,mem_union,mem_insert,mem_erase] at h ⊢
        rcases h with (rfl | rfl | ⟨hc',_,hr⟩) | (rfl | ⟨hc',hr⟩)
        · exact Or.inr ⟨hac,Or.inl haa⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hc',Or.inl hr⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hc',Or.inr hr⟩
      apply (card_le_card hh).trans
      apply (card_insert_le _ _).trans
      rw [card_erase_of_mem (mem_union_left _ ca)]
      omega
    · intro l _ r hr h
      exact (subset_erase.mp (pv.part r hr)).2 (h ▸ mem_insert_self _ _)

theorem cycle [NeZero n] (hn : 3 ≤ n) (hk : 1 ≤ k) (hk' : k < m)
    (hchoose : n ≤ m.choose k) :
    ∃ w : Fin n → Finset (Fin m), Function.Injective w ∧ (∀ i, #(w i) = k) ∧
      ∀ i, #(w i ∪ w (i+1)) = k+1 := by
  cases n with
  | zero => omega
  | succ n =>
    let U := univ (α := Fin m)
    have hU : #U = m := by simp [U]
    obtain ⟨A,hA,ha⟩ := exists_subset_card_eq (show k ≤ #U by omega)
    obtain ⟨a,ha'⟩ := card_pos.mp (show 0 < #A by omega)
    obtain ⟨d,hd,hd'⟩ := exists_mem_notMem_of_card_lt_card (show #A < #U by omega)
    let B := insert d (A.erase a)
    have hB : #B = k := by
      unfold B
      rw [card_insert_of_notMem (fun h => hd' (mem_erase.mp h).2),card_erase_of_mem ha']
      omega
    have hne : A ≠ B := fun h => hd' (h.symm ▸ (mem_insert_self _ _ : d ∈ B))
    have hab : #(A ∪ B) ≤ k+1 := by
      rw [← ha]
      apply le_trans _ (card_insert_le d A)
      exact card_le_card (union_subset (subset_insert _ _) (insert_subset (mem_insert_self _ _)
        ((erase_subset _ _).trans (subset_insert _ _))))
    obtain ⟨u,p⟩ := route (by omega : 2 ≤ n+1) (by rw [hU]; exact hchoose)
      hA (subset_univ _) ha hB hne hab
    refine ⟨fun i => u i.val,fun i j h => Fin.ext (p.inj i i.isLt j j.isLt h),fun i =>
      p.size i i.isLt,?_⟩
    intro i
    dsimp only
    rw [Fin.val_add_one]
    split
    · subst i
      rw [Fin.val_last,p.first,show n = n+1-1 by omega,p.last,union_comm]
      have := plus_one ha hB hne
      omega
    · have := Fin.val_last n
      have hlt : i.val+1 < n+1 := by omega
      have := plus_one (p.size i i.isLt) (p.size _ hlt)
        (fun e => Nat.ne_of_lt (Nat.lt_succ_self _) (p.inj i i.isLt _ hlt e))
      have := p.step _ hlt
      omega

end ATG.B.Johnson
