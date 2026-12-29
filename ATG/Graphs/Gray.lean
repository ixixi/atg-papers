module

public import ATG.Graphs.Arc

/-! Reflected binary codes in cycle order. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {I : Type} {m : ℕ}

def mirror (m a : ℕ) := if a < m then a else 2*m-1-a

def reflectBits (w : ℕ → I → Bool) (m a : ℕ) : Option I → Bool
  | none => decide (m ≤ a)
  | some i => w (mirror m a) i

def oneChange (x y : I → Bool) := ∃! i, x i ≠ y i

theorem reflect_injective (w : ℕ → I → Bool)
    (hw : ∀ a b, a < m → b < m → w a = w b → a = b) :
    ∀ a b, a < 2*m → b < 2*m → reflectBits w m a = reflectBits w m b → a = b := by
  intro a b ha hb he
  have h : (m ≤ a) ↔ (m ≤ b) := by simpa [reflectBits] using congrFun he none
  have ha' : mirror m a < m := by unfold mirror; split <;> omega
  have hb' : mirror m b < m := by unfold mirror; split <;> omega
  have hh := hw _ _ ha' hb' (funext fun i => congrFun he (some i))
  unfold mirror at hh
  split_ifs at hh <;> omega

theorem reflect_joint (w : ℕ → I → Bool) {a b : ℕ} (he : mirror m a = mirror m b)
    (ha : a<m) (hb : m≤b) :
    oneChange (reflectBits w m a) (reflectBits w m b) := by
  refine ⟨none,by simp [reflectBits,ha.not_ge,hb],?_⟩
  rintro (_|i) hi
  · rfl
  simp [reflectBits,he] at hi

theorem reflect_next (w : ℕ → I → Bool)
    (hw : ∀ a, a+1 < m → oneChange (w a) (w (a+1))) :
    ∀ a, a+1 < 2*m → oneChange (reflectBits w m a) (reflectBits w m (a+1)) := by
  intro a ha
  by_cases h : a+1 < m
  · obtain ⟨i,hi,hu⟩ := hw a h
    refine ⟨some i,by simpa [reflectBits,mirror,h,show a<m by omega] using hi,?_⟩
    rintro (_|j) hj
    · simp [reflectBits,h.not_ge,show ¬m ≤ a by omega] at hj
    exact congrArg some (hu j (by simpa [reflectBits,mirror,h,show a<m by omega] using hj))
  by_cases h' : a<m
  · exact reflect_joint w (by unfold mirror; split_ifs; omega) h' (by omega)
  have ht : mirror m a = mirror m (a+1)+1 := by unfold mirror; split_ifs; omega
  obtain ⟨i,hi,hu⟩ := hw (mirror m (a+1)) (by unfold mirror; split <;> omega)
  refine ⟨some i,by simpa [reflectBits,ht] using Ne.symm hi,?_⟩
  rintro (_|j) hj
  · simp [reflectBits,show m≤a by omega,show m≤a+1 by omega] at hj
  exact congrArg some (hu j (by simpa [reflectBits,ht] using Ne.symm hj))

theorem reflected_code (k : ℕ) :
    ∃ I : Type, ∃ _ : Fintype I, Fintype.card I = k ∧ ∃ w : ℕ → I → Bool,
      (∀ a b, a < 2^k → b < 2^k → w a = w b → a = b) ∧
      (∀ a, a+1 < 2^k → oneChange (w a) (w (a+1))) ∧
      (0 < k → oneChange (w 0) (w (2^k-1))) := by
  induction k with
  | zero =>
    exact ⟨Empty,inferInstance,rfl,fun _ _ => false,by simp,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨I,_,hc,w,hi,h,_⟩ := ih
    rw [pow_succ']
    have hp : 0 < 2^k := pow_pos (by norm_num) _
    exact ⟨Option I,inferInstance,by simp [hc],reflectBits w (2^k),reflect_injective w hi,
      reflect_next w h,fun _ => reflect_joint w (by unfold mirror; split_ifs <;> omega) hp (by omega)⟩

theorem cyclic_code (k : ℕ) (hk : 0 < k) :
    ∃ I : Type, ∃ _ : Fintype I, Fintype.card I = k ∧ ∃ w : ZMod (2^k) → I → Bool,
      Function.Injective w ∧ ∀ x, oneChange (w x) (w (x+1)) := by
  obtain ⟨I,_,hI,w,hi,hn,he⟩ := reflected_code k
  refine ⟨I,inferInstance,hI,fun x => w x.val,?_,?_⟩
  · exact fun a b h => ZMod.val_injective _ (hi _ _ a.val_lt b.val_lt h)
  intro x
  have hm : (x+1).val = (x.val+1) % 2^k := by
    rw [← ZMod.val_natCast (n:=2^k),Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val]
  change oneChange (w x.val) (w (x+1).val)
  rw [hm]
  have hx := x.val_lt
  by_cases h : x.val+1 < 2^k
  · rw [Nat.mod_eq_of_lt h]
    exact hn x.val h
  rw [show x.val+1=2^k by omega,Nat.mod_self,show x.val=2^k-1 by omega]
  obtain ⟨i,hi',hu⟩ := he hk
  exact ⟨i,Ne.symm hi',fun j hj => hu j (Ne.symm hj)⟩

end ATG.Graphs
