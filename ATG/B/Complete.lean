module

public import ATG.B.Covers
public import ATG.B.Density
public import ATG.B.SharpSamples
public import ATG.B.Nine

/-! Size comparisons for a path, its one-vertex closure and an even cycle. -/
@[expose] public section
noncomputable section
namespace ATG.B.Covers

open Finset Crown Scale Real Filter
open scoped Classical

variable {N n m t : ℕ} {c : Bool}

theorem shorten (h : Cover c N t) (hm : m < N) : Cover false m t := by
  obtain ⟨f,h⟩ := h
  refine ⟨fun i => f (Fin.castLE hm.le i),?_⟩
  intro i j e
  rw [h _ _ (by exact fun e' => e (Fin.ext (congrArg (@Fin.val N) e')))]
  simp only [Near,Fin.val_castLE,Bool.false_eq_true,false_and,or_false]
  omega

theorem close (h : Cover false n t) : Cover true (n+1) (t+2) := by
  obtain ⟨f,h⟩ := h
  let b (i : Fin n) : Finset (Fin 2) := if i.val = 0 ∨ i.val+1=n then ∅ else {Dense.bit i.val}
  let a (i : Fin n) := (f i).disjSum (b i)
  let endpt : Finset (Fin t ⊕ (Fin 2)) := (∅ : Finset (Fin t)).disjSum univ
  let g := (Fintype.equivFinOfCardEq (α:=Fin t ⊕ (Fin 2))
    (by simp : Fintype.card (Fin t ⊕ (Fin 2)) = t+2)).toEmbedding
  let X : Fin (n+1) → Finset (Fin t ⊕ (Fin 2)) := Fin.lastCases endpt a
  have new (i : Fin n) : Disjoint endpt (a i) ↔ i.val = 0 ∨ i.val+1=n := by
    rw [disjoint_left]
    by_cases e : i.val=0 ∨ i.val+1=n
    · simp only [e,iff_true]
      rintro (x|x) hx hy
      · simp [endpt] at hx
      · simp [a,b,e] at hy
    · simp only [iff_false,e]
      intro he
      exact he (a:=.inr (Dense.bit i.val)) (by simp [endpt]) (by simp [a,b,e])
  refine ⟨fun i => (X i).map g,?_⟩
  intro i j e
  rw [Finset.disjoint_map]
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · contradiction
  · simp only [X,Fin.lastCases_last,Fin.lastCases_castSucc,new,Near,Fin.val_last,
      Fin.val_castSucc,true_and,and_true]
    omega
  · rw [disjoint_comm]
    simp only [X,Fin.lastCases_last,Fin.lastCases_castSucc,new,Near,Fin.val_last,
      Fin.val_castSucc,true_and,and_true]
    omega
  · rename_i i j
    simp only [X,Fin.lastCases_castSucc,Near,Fin.val_castSucc,true_and]
    have he := h i j (fun he => e (he ▸ rfl))
    simp only [Near,Bool.false_eq_true,false_and,or_false] at he
    constructor
    · intro hd
      suffices Disjoint (f i) (f j) by have := he.mp this; omega
      rw [disjoint_left] at hd ⊢
      intro x hx hx'
      exact hd (a:=.inl x) (by simp [a,hx]) (by simp [a,hx'])
    · intro q
      have hq : i.val+1=j.val ∨ j.val+1=i.val := by omega
      have hh := disjoint_left.mp (he.mpr hq)
      rw [disjoint_left]
      rintro (x|x) hx hy
      · exact hh (inl_mem_disjSum.mp hx) (inl_mem_disjSum.mp hy)
      · simp only [a,b,inr_mem_disjSum] at hx hy
        split_ifs at hx hy <;> simp at hx hy
        have := congrArg Fin.val (hx.symm.trans hy)
        simp only [Dense.bit] at this
        omega

theorem upper [NeZero n] (hn : 3 ≤ n) {S T : Fin n → Finset (Fin t)}
    (h : Inc S T) (c : Bool) : ∃ u ≤ t+4, Cover c n u := by
  have e := even hn h
  cases c
  · exact ⟨t+2,by omega,shorten e (by omega)⟩
  · have g := close (shorten e (show n-1 < 2*n by omega))
    rw [show n-1+1=n by omega] at g
    exact ⟨_,le_rfl,g⟩

theorem lower (hn : 6 ≤ N) (h : Cover c N t) (P : Law) : t+2 ∈ sizes P (N/2) := by
  have : NeZero (N/2) := ⟨by omega⟩
  have he := close (shorten h (show 2*(N/2)-1 < N by omega))
  rw [show 2*(N/2)-1+1=2*(N/2) by omega] at he
  exact extract (by omega) P he

theorem least (h : Cover c N t) :
    IsLeast {u | Cliques c N u} (cc c N) := by
  have he : {u | Cliques c N u} = {u | Cover c N u} := by ext; simp [transpose]
  rw [he]
  exact ⟨Nat.sInf_mem ⟨_,h⟩,fun _ hh => Nat.sInf_le hh⟩

/-- Compare both families with sample counts, without a large-N hypothesis. -/
theorem compare_all (hN : 6 ≤ N) (c : Bool) (P : Law) :
    minimum P (N/2) ≤ cc c N + 2 ∧ cc c N ≤ minimum P N + 4 := by
  have : NeZero N := ⟨by omega⟩
  have ex : N ∈ sizes P N := by
    rw [possible (by omega)]
    exact ⟨fun i => {i}, fun j => {j,j+1}, fun i j => by simp⟩
  obtain ⟨S,T,inc⟩ := (possible (by omega) P).mp (Nat.sInf_mem ⟨_,ex⟩ : minimum P N ∈ sizes P N)
  obtain ⟨u,hu,hcover⟩ := upper (by omega) inc c
  have h := least hcover
  exact ⟨Nat.sInf_le (lower hN (transpose.mpr h.1) P), (h.2 (transpose.mp hcover)).trans hu⟩

end ATG.B.Covers
