module

public import ATG.B.Density
public import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.Group.Fin.Basic

/-! Consecutive levels and the bipartite disjointness problem. -/
@[expose] public section
noncomputable section
namespace ATG.B.Dense

open Finset Nat Crown
open scoped Classical

variable {n d k s : ℕ}

def Arc (n d k : ℕ) : Prop :=
  ∃ (S : Fin n → Finset (Fin d)) (T : Fin (n-1) → Finset (Fin d)),
    Function.Injective S ∧ Function.Injective T ∧
    (∀ i, #(S i) = k) ∧ (∀ j, #(T j) = k+1) ∧
    (∀ i j, S i ⊆ T j ↔ i.val = j.val ∨ i.val = j.val+1) ∧
    (∀ j, ∀ i h : Fin n, i.val = j.val → h.val = j.val+1 → T j = S i ∪ S h)

def Long (s n : ℕ) : Prop :=
  ∃ (S : Fin n → Finset (Fin (2*s))) (T : Fin (n-1) → Finset (Fin (2*s))),
    Function.Injective S ∧ Function.Injective T ∧
    (∀ i, #(S i) = s) ∧ (∀ j, #(T j) = s-1) ∧
    ∀ i j, Disjoint (S i) (T j) ↔ i.val = j.val ∨ i.val = j.val+1

def w (s : ℕ) := sSup {n | Long s n}

theorem adjacent [NeZero n] (hn : 3 ≤ n)
    (h : Design n d k (d-k-1)) :
    ∃ S : Fin n → Finset (Fin d), Function.Injective S ∧
      (∀ i, #(S i) = k) ∧ (∀ i, #(S i ∪ S (i+1)) = k+1) ∧
      Inc S (fun j => S j ∪ S (j+1)) := by
  obtain ⟨S,T,h,hs,ht⟩ := h
  have inj : Function.Injective S := fun i j e => left_le hn h e.subset
  have card (j) : #(T j) = k+1 := by
    have hh := strict_inc hn h j
    have := card_le_univ (T j)
    rw [Fintype.card_fin] at this
    rw [hs] at hh
    specialize ht j
    omega
  have e (j) : S j ∪ S (j+1) = T j := by
    have he := union_subset ((h j j).mpr (.inl rfl)) ((h (j+1) j).mpr (.inr rfl))
    have hp : k < #(S j ∪ S (j+1)) := by
      rw [← hs j]
      apply card_lt_card
      exact ⟨subset_union_left,fun h' => Cycle.successor_ne hn j
        (left_le hn h (subset_union_right.trans h'))⟩
    exact eq_of_subset_of_card_le he (by rw [card]; omega)
  exact ⟨S,inj,hs,fun i => by rw [e,card],by simpa only [e] using h⟩

theorem cut_cycle [NeZero n] (hn : 3 ≤ n) (h : Design n d k (d-k-1)) :
    Arc n d k := by
  obtain ⟨S,hinj,hs,ht,h⟩ := adjacent hn h
  let f (j : Fin (n-1)) : Fin n := ⟨j,by omega⟩
  have hs' (j : Fin (n-1)) : (f j+1).val = j.val+1 := by
    cases n with
    | zero => omega
    | succ n =>
      rw [Fin.val_add_one]
      split
      · rename_i e
        have := congrArg Fin.val e
        simp [f] at this
        omega
      · rfl
  refine ⟨S,fun j => S (f j) ∪ S (f j+1),hinj,?_,hs,fun j => ht (f j),?_,?_⟩
  · intro i j e
    exact Fin.ext (congrArg (@Fin.val n) (right_le hn h (i:=f i) (j:=f j) e.subset))
  · intro i j
    rw [h i (f j),Fin.ext_iff,Fin.ext_iff,hs']
  · intro j i r e a
    rw [show i = f j from Fin.ext e,show r = f j+1 from Fin.ext (a.trans (hs' j).symm)]

theorem long_path (h : Arc n (2*s) s) : Long s n := by
  obtain ⟨S,T,hi,hj,a,b,h,_⟩ := h
  refine ⟨S,fun j => (T j)ᶜ,hi,fun _ _ he => hj (compl_injective he),a,?_,?_⟩
  · intro j
    rw [card_compl,Fintype.card_fin,b]
    omega
  · intro i j
    rw [← h,disjoint_left,subset_iff]
    simp

theorem long_le (h : Long s n) : n ≤ centralBinom s := by
  obtain ⟨S,_,hi,_,a,_⟩ := h
  have hu : univ.image S ⊆ (univ : Finset (Fin (2*s))).powersetCard s := by
    intro X hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_powersetCard.mpr ⟨subset_univ _,a i⟩
  simpa [card_image_of_injective _ hi,centralBinom] using card_le_card hu

theorem max_length (h : Long s n) : n ≤ w s ∧ w s ≤ centralBinom s := by
  have hb : ∀ m ∈ {m | Long s m}, m ≤ centralBinom s := fun _ h => long_le h
  exact ⟨le_csSup ⟨_,hb⟩ h,csSup_le ⟨n,h⟩ hb⟩

theorem middle : ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ, ∀ s : ℕ, D ≤ s →
    ∀ (n : ℕ) [NeZero n], 3 ≤ n → (n:ℝ) ≤ c*centralBinom s →
    Design n (2*s) s (2*s-s-1) := by
  obtain ⟨c,hc,D,h⟩ := layers (1/4) (by norm_num) (by norm_num)
  refine ⟨c,hc,D,fun s hs => h _ _ (by omega) ?_ ?_⟩ <;> push_cast <;> linarith

theorem dense_paths :
    ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ, ∀ d k : ℕ, D ≤ d →
      δ*d ≤ k → (k:ℝ) ≤ (1-δ)*d → ∃ n : ℕ, c*d.choose k ≤ n ∧ Arc n d k := by
  intro δ hp hq
  obtain ⟨c,hc,D,h⟩ := layers δ hp hq
  obtain ⟨A,ha⟩ := exists_nat_gt (4/c)
  refine ⟨c/2,by positivity,A+D+2,?_⟩
  intro d k hd u v
  have pos : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h1 : 0 < k := by exact_mod_cast (mul_pos hp pos).trans_le u
  have h2 : k < d := by exact_mod_cast (show (k:ℝ) < d by nlinarith)
  have big : d ≤ d.choose k := by
    have a := Nat.choose_le_choose (k-1) (show k-1+1 ≤ d-1 by omega)
    have b := Nat.choose_le_choose k (show k ≤ d-1 by omega)
    have c := Nat.choose_le_choose (d-k-1) (show d-k-1+1 ≤ d-1 by omega)
    rw [Nat.choose_succ_self_right] at a c
    rw [Nat.choose_symm_of_eq_add (show d-1=d-k-1+k by omega)] at c
    have := Nat.choose_succ_succ' (d-1) (k-1)
    rw [show d-1+1=d by omega,show k-1+1=k by omega] at this
    omega
  have ha' : 4 ≤ c*(d.choose k:ℝ) := by
    rw [div_lt_iff₀ hc] at ha
    have h3 : (A:ℝ) ≤ d.choose k := by exact_mod_cast (show A ≤ d.choose k by omega)
    nlinarith
  let n := ⌊c*d.choose k⌋₊
  have h4 : c*d.choose k < n+1 := Nat.lt_floor_add_one _
  have hn : 3 ≤ n := by exact_mod_cast (show (3:ℝ) ≤ n by linarith)
  have : NeZero n := ⟨by omega⟩
  exact ⟨n,by linarith,cut_cycle hn (h _ _ (by omega) u v n hn (Nat.floor_le (by positivity)))⟩

theorem w_bounds :
    ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ, ∀ s : ℕ, D ≤ s →
      c * centralBinom s ≤ w s ∧ w s ≤ centralBinom s := by
  obtain ⟨c,hc,D,h⟩ := dense_paths (1/4) (by norm_num) (by norm_num)
  refine ⟨c,hc,D,?_⟩
  intro s hs
  obtain ⟨m,hm,p⟩ := h (2*s) s (by omega) (by push_cast; linarith) (by push_cast; linarith)
  obtain ⟨a,b⟩ := max_length (long_path p)
  exact ⟨hm.trans (Nat.cast_le.mpr a),b⟩

theorem doubles (s C : ℕ) : 2^C*centralBinom s ≤ centralBinom (s+C) := by
  induction C with
  | zero => simp
  | succ C ih =>
    have h := succ_mul_centralBinom_succ (s+C)
    rw [pow_succ,mul_right_comm,Nat.add_succ]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < s+C+1 by omega)
    nlinarith [Nat.mul_le_mul_left (2*(s+C+1)) ih]

theorem constant_shift : ∃ C : ℕ, ∀ k : ℕ, centralBinom k ≤ w (k+C) := by
  obtain ⟨c,hc,D,h⟩ := w_bounds
  obtain ⟨A,ha⟩ := exists_nat_gt (1/c)
  refine ⟨A+D,?_⟩
  intro k
  have h1 : (1:ℝ) ≤ c*2^(A+D) := by
    have h2 : (A:ℝ) ≤ 2^(A+D) := by
      exact_mod_cast (show A ≤ 2^(A+D) by have := Nat.lt_two_pow_self (n:=A+D); omega)
    rw [div_lt_iff₀ hc] at ha
    nlinarith
  have h2 : (2:ℝ)^(A+D)*centralBinom k ≤ centralBinom (k+(A+D)) := by
    exact_mod_cast doubles k (A+D)
  exact_mod_cast (show (centralBinom k:ℝ) ≤ w (k+(A+D)) by
    calc
      _ ≤ (c*2^(A+D))*centralBinom k := le_mul_of_one_le_left (by positivity) h1
      _ ≤ c*centralBinom (k+(A+D)) := by rw [mul_assoc]; gcongr
      _ ≤ _ := (h _ (by omega)).1)

end ATG.B.Dense
