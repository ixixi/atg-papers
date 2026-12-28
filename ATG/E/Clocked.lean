module

public import ATG.E.Eliminate

/-! Time expansion for any finite family of moves in a parallel stage. -/

@[expose] public section

namespace ATG.Projective
open Finset
noncomputable section

variable {X : Type} {C : Stock X → Stock X → Prop} {h : ℕ}

structure ParallelRule (C : Stock X → Stock X → Prop) : Prop where
  thin : ∀ {s t}, t ≤ s → C s t
  sum : ∀ {a b c d}, C a b → C c d → C (a+c) (b+d)
  trim : ∀ {a b c}, C a b → c ≤ b → C a c

inductive Exec (C : Stock X → Stock X → Prop) : ℕ → Stock X → Stock X → Prop
  | zero {s t} (h : t ≤ s) : Exec C 0 s t
  | step {s t u n} (a : Exec C n s t) (b : C t u) : Exec C (n+1) s u

def slot (i : Fin (h+1)) (s : Stock X) : Stock (Fin (h+1) × X) :=
  fun p => if p.1 = i then s p.2 else 0

def atTime (s : Stock (Fin (h+1) × X)) (i : Fin (h+1)) : Stock X :=
  fun x => s (i,x)

def Clocked (C : Stock X → Stock X → Prop) (a b : Stock (Fin (h+1) × X)) : Prop :=
  atTime b 0 = 0 ∧ atTime a (Fin.last h) = 0 ∧
  ∀ i : Fin h, C (atTime a i.castSucc) (atTime b i.succ)

theorem clocked_sum (hc : ParallelRule C) {a b c d : Stock (Fin (h+1) × X)}
    (ha : Clocked C a b) (hb : Clocked C c d) : Clocked C (a+c) (b+d) := by
  have he (s t : Stock (Fin (h+1) × X)) (i : Fin (h+1)) :
      atTime (s+t) i = atTime s i + atTime t i := rfl
  exact ⟨by rw [he,ha.1,hb.1,add_zero], by rw [he,ha.2.1,hb.2.1,add_zero],
    fun i => hc.sum (ha.2.2 i) (hb.2.2 i)⟩

theorem clocked_step (hc : ParallelRule C) {s t : Stock X} (a : C s t) (i : Fin h) :
    Clocked C (slot i.castSucc s) (slot i.succ t) := by
  refine ⟨by ext; simp [atTime,slot,eq_comm], by ext; simp [atTime,slot,eq_comm],fun j => ?_⟩
  by_cases hj : j = i
  · subst j
    unfold atTime slot; simp; exact a
  · apply hc.thin
    intro x
    simp [slot,atTime,hj]

theorem clocked_exec (hc : ParallelRule C) {a b : Stock (Fin (h+1) × X)}
    {s t : Stock X} {p q : ℕ} (ha : Clocked C a b)
    (hb : p • slot (Fin.last h) t + a ≤ q • slot 0 s + b) :
    Exec C h (q • s) (p • t) := by
  let f := fun i : Fin (h+1) => atTime (p • slot (Fin.last h) t + a) i
  have hi (j : Fin (h+1)) (hj : j ≠ 0) : f j ≤ atTime b j := by
    intro x
    simpa [f,atTime,slot,hj] using hb (j,x)
  have hs (k : ℕ) (hk : k ≤ h) : Exec C k (q • s) (f ⟨k,Nat.lt_succ_of_le hk⟩) := by
    induction k with
    | zero =>
      apply Exec.zero
      intro x
      have hz : b (0,x) = 0 := congrFun ha.1 x
      change (p • slot (Fin.last h) t + a) (0,x) ≤ _
      exact (hb (0,x)).trans (by simp [slot,hz])
    | succ k ih =>
      let i : Fin h := ⟨k,hk⟩
      have he : f i.castSucc = atTime a i.castSucc := by
        funext x
        simp [f,atTime,slot]
      apply Exec.step (ih (Nat.le_of_succ_le hk))
      change C (f i.castSucc) (f i.succ)
      rw [he]
      exact hc.trim (ha.2.2 i) (hi _ (Fin.succ_ne_zero _))
  have he : f (Fin.last h) = p • t := by
    funext x
    have hz : a (Fin.last h,x) = 0 := congrFun ha.2.1 x
    simp [f,atTime,slot,hz]
  rw [← he]
  exact hs h le_rfl

variable [Fintype X]

def CoversPrice (G : Finset (Stock X × Stock X)) (u v : Stock X) : Prop :=
  ∀ m ∈ G, v ⬝ᵥ m.2 ≤ u ⬝ᵥ m.1

theorem dot_slot (w : Stock (Fin (h+1) × X)) (s : Stock X) (i : Fin (h+1)) :
    w ⬝ᵥ slot i s = atTime w i ⬝ᵥ s := by
  unfold dotProduct
  rw [Fintype.sum_prod_type,Fintype.sum_eq_single i]
  · simp [slot,atTime]
  · intro j hj; simp [slot,hj]

theorem timed_balance (hc : ParallelRule C) (G : Finset (Stock X × Stock X))
    (hg : ∀ m ∈ G, C m.1 m.2) (hm : Supports G 1)
    (h : ℕ) (s t : Stock X) (ht : t ≠ 0) :
    ∃ (W : Fin (h+1) → Stock X) (q p : ℕ),
      (∀ i : Fin h, CoversPrice G (W i.castSucc) (W i.succ)) ∧
      0 < W (Fin.last h) ⬝ᵥ t ∧ 0 < q ∧
      p * (W (Fin.last h) ⬝ᵥ t) = q * (W 0 ⬝ᵥ s) ∧ Exec C h (q • s) (p • t) := by
  classical
  let f := fun m : Fin h × (Stock X × Stock X) =>
    (slot m.1.castSucc m.2.1,slot m.1.succ m.2.2)
  let T := (univ ×ˢ G).image f
  have hz : Clocked (h := h) C 0 0 := ⟨rfl,rfl,fun _ => hc.thin le_rfl⟩
  have hg' (m) (hmem : m ∈ T) : Clocked C m.1 m.2 := by
    obtain ⟨⟨i,n⟩,hin,rfl⟩ := mem_image.mp hmem
    exact clocked_step hc (hg n (mem_product.mp hin).2) i
  have hm' : Supports T 1 := by
    intro m hmem
    obtain ⟨⟨i,n⟩,hin,rfl⟩ := mem_image.mp hmem
    simp only [f,dot_slot]
    exact hm n (mem_product.mp hin).2
  have ht' : slot (Fin.last h) t ≠ 0 := by
    intro he
    exact ht (funext fun x => by simpa [slot] using congrFun he (Fin.last h,x))
  obtain ⟨w,a,b,q,p,hw,hwt,hq,he,ha,hb⟩ := balance_price T hz (clocked_sum hc)
    hg' hm' (slot 0 s) (slot (Fin.last h) t) ht'
  simp only [dot_slot] at hwt he
  refine ⟨atTime w,q,p,?_,hwt,hq,he,clocked_exec hc ha hb⟩
  intro i m hmem
  have hu := hw _ (mem_image_of_mem f (mem_product.mpr ⟨mem_univ i,hmem⟩ :
    (i,m) ∈ univ ×ˢ G))
  simpa only [f,dot_slot] using hu

end
end ATG.Projective
