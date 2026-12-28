module

public import ATG.B.Mass
public import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.Group.Fin.Basic

/-! Close a prefix and its reverse, with a third copy of the start for odd lengths. -/
@[expose] public section
noncomputable section
namespace ATG.B.Dense

open Finset
open scoped Classical
variable {α β : Type} [DecidableEq α] [DecidableEq β]
    {d k n r : ℕ} {P : Region} {X Y : F} {f : ℕ → M} {v : ℕ → F}

def mark (s : Finset α) (a : β) := s.disjSum {a}

def Edge (k : ℕ) (x y z : Finset α) : Prop :=
  #(x ∪ y) = k+1 ∧ (z ⊆ x ∪ y → z = x ∨ z = y)

theorem flip {x y z : Finset α} (h : Edge k x y z) : Edge k y x z := by
  unfold Edge at *
  rwa [union_comm,or_comm]

theorem lift_edge {x y z : Finset α} {a c : β} (h : a = c → Edge k x y z)
    (size : #(x ∪ y) = k+1) :
    Edge (k+1) (mark x a) (mark y a) (mark z c) := by
  have e : mark x a ∪ mark y a = mark (x ∪ y) a := by
    ext (u|u) <;> simp [mark]
  unfold Edge
  rw [e]
  refine ⟨by simp [mark,size],?_⟩
  simp only [mark,disjSum_subset,toLeft_disjSum,toRight_disjSum,singleton_subset_iff,mem_singleton]
  rintro ⟨hs,rfl⟩
  rcases (h rfl).2 hs with rfl|rfl <;> simp

theorem switch_edge {x z : Finset α} {a b c : β} (h : a ≠ b) (hx : #x = k) (hz : #z = k) :
    Edge (k+1) (mark x a) (mark x b) (mark z c) := by
  have e : mark x a ∪ mark x b = x.disjSum {a,b} := by
    ext (u|u) <;> simp [mark]
  unfold Edge
  rw [e]
  refine ⟨by rw [card_disjSum,hx,card_pair h],?_⟩
  simp only [mark,disjSum_subset,toLeft_disjSum,toRight_disjSum,singleton_subset_iff,
    mem_insert,mem_singleton]
  rintro ⟨hs,rfl|rfl⟩ <;> rw [eq_of_subset_of_card_le hs (by omega)] <;> simp

theorem path {i j} (w : Walk k n P X Y f v) (hi : i+1 < n) (hj : j < n) :
    Edge (k+1) (mark (v i) (f i)) (mark (v (i+1)) (f (i+1))) (mark (v j) (f j)) := by
  have hs := w.step i hi
  split at hs
  · rename_i he
    rw [← he]
    apply lift_edge _ hs.1
    intro hm
    refine ⟨hs.1,?_⟩
    intro h
    rcases hs.2.2 j hj hm.symm h with rfl|rfl <;> simp
  · rename_i he
    rw [hs]
    exact switch_edge he (w.atPt _ hi).1 (w.atPt _ hj).1

def turn (n i : ℕ) := if i < n/2 then i else 2*(n/2)-1-i
def copy (n i : ℕ) : Fin 3 := if i < n/2 then 0 else if i < 2*(n/2) then 1 else 2

theorem turn_lt (hn : 3 ≤ n) (hr : n ≤ 2*r+1) (i : Fin n) : turn n i < r := by
  unfold turn
  split <;> omega

theorem unfold_turn (i j : Fin n) (h : turn n i = turn n j) (e : copy n i = copy n j) :
    i = j := by
  unfold turn at h
  unfold copy at e
  apply Fin.ext
  split_ifs at e h <;> omega

theorem next [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (copy n i = copy n (i+1).val ∧
      (turn n i + 1 = turn n (i+1).val ∨ turn n (i+1).val + 1 = turn n i)) ∨
    (copy n i ≠ copy n (i+1).val ∧ turn n i = turn n (i+1).val) := by
  cases n with
  | zero => omega
  | succ n =>
    have := Fin.val_last n
    simp only [copy,turn,Fin.val_add_one]
    split_ifs <;> omega

theorem fold_cycle [NeZero n] (hn : 3 ≤ n) (hr : n ≤ 2*r+1)
    (w : Walk k r P X Y f v) (U : F) (hu : #U = d)
    (hv : ∀ i < r, v i ⊆ U) :
    Crown.Design n (d+27) (k+2) (d+27-(k+2)-1) := by
  let W := (U.disjSum (univ : Finset M)).disjSum (univ : Finset (Fin 3))
  have card : #W = d+27 := by simp [W,hu,M]
  let g := Fintype.equivFinOfCardEq (α:=↥W) (by simpa using card : Fintype.card ↥W = d+27)
  let enc := fun x => if h : x ∈ W then g ⟨x,h⟩ else 0
  have he : Set.InjOn enc ↑W := by
    intro a ha b hb e
    simp only [enc,dite_eq_left (show a ∈ W from ha),dite_eq_left (show b ∈ W from hb)] at e
    exact congrArg Subtype.val (g.injective e)
  let u j := mark (v j) (f j)
  let row (i : Fin n) := mark (u (turn n i)) (copy n i)
  have hs (j) (hj : j < r) : #(u j) = k+1 := by simp [u,mark,(w.atPt _ hj).1]
  have hrow (i) : row i ⊆ W := disjSum_mono
    (disjSum_mono (hv _ (turn_lt hn hr i)) (subset_univ _)) (subset_univ _)
  have inj : Function.Injective row := by
    intro i j e
    simp only [row,u,mark,disjSum_inj,singleton_inj] at e
    exact unfold_turn _ _ (w.inj _ (turn_lt hn hr i) _ (turn_lt hn hr j) e.1.2 e.1.1) e.2
  have edge (i j : Fin n) : Edge (k+2) (row i) (row (i+1)) (row j) := by
    have hq := turn_lt hn hr j
    have h := turn_lt hn hr i
    have h' := turn_lt hn hr (i+1)
    rcases next hn i with ⟨e,q|q⟩|⟨e,q⟩
    · unfold row
      rw [← e,← q]
      rw [← q] at h'
      exact lift_edge (fun _ => path w h' hq) (path w h' hq).1
    · apply flip
      unfold row
      rw [e,← q]
      rw [← q] at h
      exact lift_edge (fun _ => path w h hq) (path w h hq).1
    · unfold row
      rw [← q]
      exact switch_edge e (hs _ h) (hs _ hq)
  have both (i : Fin n) : row i ∪ row (i+1) ⊆ W := union_subset (hrow i) (hrow _)
  refine ⟨fun i => (row i).image enc,fun j => (row j ∪ row (j+1)).image enc,?_,?_,?_⟩
  · intro i j
    constructor
    · intro h
      have sub : row i ⊆ row j ∪ row (j+1) := by
        intro x hx
        obtain ⟨y,hy,he'⟩ := mem_image.mp (h (mem_image_of_mem enc hx))
        exact he (both j hy) (hrow i hx) he' ▸ hy
      exact ((edge j i).2 sub).imp (fun p => inj p) (fun p => inj p)
    · rintro (rfl|rfl)
      · exact image_mono enc subset_union_left
      · exact image_mono enc subset_union_right
  · intro i
    rw [card_image_of_injOn (he.mono (hrow i))]
    simp [row,mark,hs _ (turn_lt hn hr i)]
  · intro j
    rw [card_image_of_injOn (he.mono (both j)),(edge j j).1]
    omega

end ATG.B.Dense
