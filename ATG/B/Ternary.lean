module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Basic

/-! Simple cycles of every length in the ternary Hamming graph. -/

@[expose] public section

namespace ATG.B.Ternary

abbrev Letter := Fin 3
abbrev Word (k : ℕ) := Fin k → Letter

variable {k n m : ℕ}

/-- Two words differ in exactly one coordinate. -/
def Near (u v : Word k) : Prop :=
  ∃ i, u i ≠ v i ∧ ∀ j, j ≠ i → u j = v j

def put (a : Letter) (u : Word k) : Word (k+1) := Fin.cons a u

theorem put_inj {a b : Letter} {u v : Word k} (h : put a u = put b v) :
    a = b ∧ u = v :=
  ⟨by simpa [put] using congrFun h 0,
   funext fun i => by simpa [put] using congrFun h i.succ⟩

theorem change_head {a b : Letter} (h : a ≠ b) (u : Word k) : Near (put a u) (put b u) := by
  refine ⟨0,by simpa [put] using h,?_⟩
  intro j
  cases j using Fin.cases <;> simp [put]

theorem same_head {u v : Word k} (h : Near u v) (a : Letter) :
    Near (put a u) (put a v) := by
  obtain ⟨i,hi,h⟩ := h
  refine ⟨i.succ,by simpa [put] using hi,?_⟩
  intro j
  cases j using Fin.cases
  · simp [put]
  · intro h'
    simpa [put] using h _ (fun e => h' (congrArg Fin.succ e))

/-- A simple path on n vertices, represented on its first n indices. -/
structure Route (w : ℕ → Word k) (n : ℕ) (x y : Word k) : Prop where
  pos : 0 < n
  start : w 0 = x
  finish : w (n-1) = y
  inj : ∀ i < n, ∀ j < n, w i = w j → i = j
  step : ∀ i, i+1 < n → Near (w i) (w (i+1))

variable {u v : ℕ → Word k} {x y z r : Word k}

theorem route_put (h : Route u n x y) (a : Letter) :
    Route (fun i => put a (u i)) n (put a x) (put a y) :=
  ⟨h.pos,congrArg _ h.start,congrArg _ h.finish,
   fun i hi j hj e => h.inj i hi j hj (put_inj e).2,
   fun i hi => same_head (h.step i hi) a⟩

def join (n : ℕ) (u v : ℕ → Word k) (i : ℕ) := if i < n then u i else v (i-n)

theorem route_join (hu : Route u n x y) (hv : Route v m z r)
    (h : Near y z) (hd : ∀ i j, u i ≠ v j) : Route (join n u v) (n+m) x r := by
  have hn := hu.pos
  have hm := hv.pos
  refine ⟨by omega,by simpa [join,hn] using hu.start,?_,?_,?_⟩
  · rw [join, ite_eq_right (by omega), show n+m-1-n = m-1 by omega, hv.finish]
  · intro i hi j hj e
    unfold join at e
    split at e <;> split at e
    · exact hu.inj i (by omega) j (by omega) e
    · exact (hd _ _ e).elim
    · exact (hd _ _ e.symm).elim
    · have := hv.inj (i-n) (by omega) (j-n) (by omega) e
      omega
  · intro i hi
    by_cases hsmall : i+1 < n
    · rw [join,ite_eq_left (by omega),join,ite_eq_left hsmall]
      exact hu.step i hsmall
    by_cases he : i+1 = n
    · rw [join,ite_eq_left (by omega),join,he,ite_eq_right (lt_irrefl _), Nat.sub_self,hv.start]
      rw [show i = n-1 by omega,hu.finish]
      exact h
    rw [join,ite_eq_right (by omega),join,ite_eq_right (by omega),show i+1-n = i-n+1 by omega]
    exact hv.step (i-n) (by omega)

def origin (k : ℕ) : Word k := fun _ => 0

theorem third (a b : Letter) : ∃ c : Letter, a ≠ c ∧ c ≠ b := by
  revert a b
  decide

theorem short_route (a b : Letter) (hab : a ≠ b) (u : Word k)
    (h : 2 ≤ n) (h' : n ≤ 3) :
    ∃ w, Route w n (put a u) (put b u) := by
  have ha : Route (fun _ => put a u) 1 (put a u) (put a u) :=
    ⟨by decide, rfl, rfl,by intros; omega,by intros; omega⟩
  have hb : Route (fun _ => put b u) 1 (put b u) (put b u) :=
    ⟨by decide, rfl, rfl,by intros; omega,by intros; omega⟩
  rcases (show n = 2 ∨ n = 3 by omega) with rfl|rfl
  · exact ⟨_,route_join ha hb (change_head hab _) (fun _ _ e => hab (put_inj e).1)⟩
  obtain ⟨c,hac,hcb⟩ := third a b
  have hc : Route (fun _ => put c u) 1 (put c u) (put c u) :=
    ⟨by decide, rfl, rfl,by intros; omega,by intros; omega⟩
  have hd := route_join ha hc (change_head hac _) (fun _ _ e => hac (put_inj e).1)
  refine ⟨_,route_join hd hb (change_head hcb _) ?_⟩
  intro i j e
  unfold join at e
  split at e
  · exact hab (put_inj e).1
  · exact hcb (put_inj e).1

theorem split_two (h : 4 ≤ n) (h' : n ≤ 2*m) :
    ∃ i j, 2 ≤ i ∧ i ≤ m ∧ 2 ≤ j ∧ j ≤ m ∧ n = i+j := by
  exact ⟨n/2,n-n/2,by omega⟩

/-- Use two layers with a shared intermediate tail, or three layers with
the tails visiting 0, 1, 2, 0 at the layer boundaries. -/
theorem routes (k n : ℕ) (h : 2 ≤ n) (h' : n ≤ 3^(k+1)) (a b : Letter) (hab : a ≠ b) :
    ∃ w, Route w n (put a (origin k)) (put b (origin k)) := by
  induction k generalizing n a b with
  | zero => exact short_route _ _ hab _ h h'
  | succ k ih =>
    by_cases hs : n ≤ 3
    · exact short_route _ _ hab _ h hs
    have h0 : put 0 (origin k) = origin (k+1) := by
      funext i
      cases i using Fin.cases <;> simp [put, origin]
    rw [← h0]
    let m := 3^(k+1)
    by_cases h2 : n ≤ 2*m
    · obtain ⟨i,j,hi,hi',hj,hj',rfl⟩ := split_two (by omega) h2
      obtain ⟨u,hu⟩ := ih i hi hi' 0 1 (by decide)
      obtain ⟨v,hv⟩ := ih j hj hj' 1 0 (by decide)
      exact ⟨_,route_join (route_put hu a) (route_put hv b)
        (change_head hab _) (fun _ _ e => hab (put_inj e).1)⟩
    have hm : 3 ≤ m := by
      unfold m
      rw [Nat.pow_succ]
      have : 0 < 3^k := Nat.pow_pos (by decide)
      omega
    rw [Nat.pow_succ] at h'
    change n ≤ m * 3 at h'
    obtain ⟨i,j,hi,hi',hj,hj',he⟩ := split_two (n := n-m) (m := m) (by omega) (by omega)
    rw [show n = i+j+m by omega]
    obtain ⟨u,hu⟩ := ih i hi hi' 0 1 (by decide)
    obtain ⟨v,hv⟩ := ih j hj hj' 1 2 (by decide)
    obtain ⟨w,hw⟩ := ih m (by omega) le_rfl 2 0 (by decide)
    obtain ⟨c,hac,hcb⟩ := third a b
    have hd := route_join (route_put hu a) (route_put hv c)
      (change_head hac _) (fun _ _ e => hac (put_inj e).1)
    refine ⟨_,route_join hd (route_put hw b) (change_head hcb _) ?_⟩
    intro i' j' e
    unfold join at e
    split at e
    · exact hab (put_inj e).1
    · exact hcb (put_inj e).1

theorem pancyclic [NeZero n] (hn : 3 ≤ n) (hk : n ≤ 3^k) :
    ∃ w : Fin n → Word k, Function.Injective w ∧ ∀ i, Near (w i) (w (i+1)) := by
  cases k with
  | zero => simp at hk; omega
  | succ k =>
    obtain ⟨u,hu⟩ := routes k n (by omega) hk 0 1 (by decide)
    refine ⟨fun i => u i.val,fun i j e => Fin.ext (hu.inj i i.isLt j j.isLt e),?_⟩
    cases n with
    | zero => omega
    | succ n =>
      intro i
      dsimp only
      rw [Fin.val_add_one]
      split
      · subst i
        rw [Fin.val_last,hu.start,show n = n+1-1 by omega]
        exact hu.finish.symm ▸ change_head (by decide : (1:Letter) ≠ 0) _
      · have := Fin.val_last n
        exact hu.step _ (by omega)

end ATG.B.Ternary
