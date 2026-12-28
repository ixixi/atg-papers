module

public import ATG.B.Antichain
public import ATG.B.Mixed
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FieldSimp

/-! Uniform cycles with freely chosen labels. -/
@[expose] public section
noncomputable section

namespace ATG.B.Crown

open Finset ATG.B.Cycle Mixed ATG.Types
open scoped Classical

structure Law where
  z : ℝ
  x : ℝ
  y : ℝ
  hz : 0 < z
  hx : 0 < x
  hy : 0 < y
  total : z+x+y = 1

variable {n t a b : ℕ} {P : Law} {s : ℝ}

/-- A particular sample count is available, but the labels and tests are free. -/
def Win (P : Law) (n t : ℕ) (s : ℝ) : Prop :=
  ∃ (_ : NeZero n) (L R : Fin n → Word t), Function.Injective L ∧ Function.Injective R ∧
    s ∈ feasible Prod.fst Prod.snd (target L R) (iid t P.z P.x P.y)

def sizes (P : Law) (n : ℕ) := {t | ∃ s, 0 < s ∧ Win P n t s}

def best (P : Law) (n : ℕ) : ℝ := sSup {s | ∃ t, Win P n t s}

def mass (P : Law) (t a b : ℕ) : ℝ := P.x^a * P.y^b * P.z^(t-a-b)

theorem mass_pos (P : Law) (t a b : ℕ) : 0 < mass P t a b :=
  mul_pos (mul_pos (pow_pos P.hx _) (pow_pos P.hy _)) (pow_pos P.hz _)

theorem mass_eq {u v : Word t} (h : ones u ⊆ zeros v) (P : Law) :
    iid t P.z P.x P.y (u,v) = mass P t #(ones u) (t-#(zeros v)) := by
  let f := fun i => cell P.z P.x P.y (u i) (v i)
  have hx (i) (hi : i ∈ ones u) : f i = P.x := by
    have hu := (mem_filter.mp hi).2
    have hv := (mem_filter.mp (h hi)).2
    simp [f,hu,hv,cell]
  have hy (i) (hi : i ∈ (zeros v)ᶜ) : f i = P.y := by
    have hu : i ∉ ones u := fun hm => (mem_compl.mp hi) (h hm)
    simp [ones,zeros] at hi hu
    simp [f,hu,hi,cell]
  have hz (i) (hi : i ∈ zeros v \ ones u) : f i = P.z := by
    simp [ones,zeros] at hi
    simp [f,hi,cell]
  have hl := card_le_card h
  have hr := card_le_univ (zeros v)
  rw [Fintype.card_fin] at hr
  change (∏ i, f i) = _
  rw [← prod_mul_prod_compl (zeros v), ← prod_sdiff h, prod_congr rfl hz,
    prod_congr rfl hx, prod_congr rfl hy,prod_const,prod_const,prod_const,
    card_sdiff_of_subset h,card_compl,Fintype.card_fin,mass,show t-#(ones u)-(t-#(zeros v)) =
      #(zeros v)-#(ones u) by omega]
  ring

variable [NeZero n]

def Inc (S T : Fin n → Finset (Fin t)) : Prop :=
  ∀ i j, S i ⊆ T j ↔ i = j ∨ i = j+1

def Design (n t a b : ℕ) [NeZero n] : Prop :=
  ∃ S T : Fin n → Finset (Fin t), Inc S T ∧ (∀ i, #(S i) = a) ∧ (∀ j, t - #(T j) = b)

variable {S T : Fin n → Finset (Fin t)}

theorem left_le (hn : 3 ≤ n) (h : Inc S T) {i j : Fin n} (hs : S i ⊆ S j) : i = j :=
  cycle_antichain hn h hs

theorem right_le (hn : 3 ≤ n) (h : Inc S T) {i j : Fin n} (hs : T i ⊆ T j) : i = j := by
  by_contra hne
  have hi := ((h i j).mp (((h i i).mpr (Or.inl rfl)).trans hs)).resolve_left hne
  have hj := ((h (i+1) j).mp (((h _ i).mpr (Or.inr rfl)).trans hs)).resolve_right
    (fun he => hne (add_right_cancel he))
  exact two_steps_ne hn j (by rw [← hi,hj])

theorem reverse_false (hn : 3 ≤ n) (h : Inc S T) (i j : Fin n) : ¬ T i ⊆ S j := by
  intro ht
  have he := left_le hn h (((h i i).mpr (Or.inl rfl)).trans ht)
  have he' := left_le hn h (((h (i+1) i).mpr (Or.inr rfl)).trans ht)
  exact successor_ne hn i (he'.trans he.symm)

theorem strict_inc (hn : 3 ≤ n) (h : Inc S T) (i : Fin n) : #(S i) < #(T i) :=
  card_lt_card ⟨(h i i).mpr (Or.inl rfl),reverse_false hn h _ _⟩

/-- Use the extra point on the lower level only. -/
theorem two_levels (hn : 3 ≤ n) (h : Inc S T) :
    2*n ≤ (t+1).choose ((t+1)/2) := by
  let G : Bool × Fin n → Finset (Option (Fin t)) := fun p =>
    if p.1 then insert none ((S p.2).image some) else (T p.2).image some
  have hm : ∀ ⦃i j⦄, G i ⊆ G j → i = j := by
    rintro ⟨b,i⟩ ⟨c,j⟩ hle
    cases b <;> cases c
    · suffices T i ⊆ T j from by rw [right_le hn h this]
      intro k hk
      have := @hle (some k) (by simp [G,hk])
      simpa [G] using this
    · apply (reverse_false hn h i j).elim
      intro k hk
      have := @hle (some k) (by simp [G,hk])
      simpa [G] using this
    · have := @hle none (by simp [G])
      simp [G] at this
    · suffices S i ⊆ S j from by rw [left_le hn h this]
      intro k hk
      have := @hle (some k) (by simp [G,hk])
      simpa [G] using this
  have ha : IsAntichain (· ⊆ ·) (↑(univ.image G) : Set (Finset (Option (Fin t)))) := by
    intro A hA B hB hne hab
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    obtain ⟨j,_,rfl⟩ := mem_image.mp hB
    exact hne (congrArg G (hm hab))
  have hi : Function.Injective G := fun _ _ e => hm e.subset
  simpa only [card_image_of_injective _ hi,card_univ,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,Fintype.card_option] using ha.sperner

theorem target_apply {L R : Fin n → Word t} (hl : Function.Injective L)
    (hr : Function.Injective R) (i j : Fin n) :
    target L R (L i,R j) = if i = j ∨ i = j+1 then ((2:ℝ)*n)⁻¹ else 0 := by
  have hmem : (L i,R j) ∈ Set.range (edge L R) ↔ i = j ∨ i = j+1 := by
    constructor
    · rintro ⟨⟨k,b⟩,hk⟩
      have he := hr (show R k = R j from congrArg Prod.snd hk)
      subst k
      have hi := hl (show L (if b then j+1 else j) = L i from congrArg Prod.fst hk)
      cases b <;> simp_all
    · rintro (rfl|rfl)
      · exact ⟨(i,false),rfl⟩
      · exact ⟨(j,true),rfl⟩
  simp only [target,hmem]

omit [NeZero n] in
theorem win_bounds (w : Win P n t s) : 0 ≤ s ∧ s ≤ 1 := by
  obtain ⟨_,_,_,_,_,h⟩ := w
  exact h.1

theorem win_upper (hs : 0 < s) (w : Win P n t s) :
    ∃ S T : Fin n → Finset (Fin t), Inc S T ∧
      ∀ i, s ≤ (2*n:ℝ) * mass P t #(S i) (t-#(T i)) := by
  obtain ⟨_,L,R,hl,hr,_,a,b,ha,hb,h⟩ := w
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have h2 : (0:ℝ) < 2*n := by positivity
  have hinc : Inc (ones ∘ L) (zeros ∘ R) := by
    apply support_cycle P.hz P.hx P.hy (a := a) (b := b)
    intro i j
    specialize h (L i,R j)
    dsimp only at h
    rw [h, target_apply hl hr]
    split <;> simp_all [hs.ne',hn.ne']
  refine ⟨_,_,hinc,?_⟩
  intro i
  have he := h (L i,R i)
  dsimp only at he
  rw [target_apply hl hr,ite_eq_left (Or.inl rfl),← div_eq_mul_inv] at he
  rw [mul_comm,← div_le_iff₀ h2,← he,mass_eq ((hinc i i).mpr (Or.inl rfl))]
  have hp := (mass_pos P t #(ones (L i)) (t-#(zeros (R i)))).le
  exact (mul_le_of_le_one_right (mul_nonneg hp (ha _).1) (hb _).2).trans
    (mul_le_of_le_one_right hp (ha _).2)

theorem design_filter (hn : 3 ≤ n) (h : Inc S T) (ha : ∀ i, #(S i) = a)
    (hb : ∀ j, t-#(T j) = b) (P : Law) :
    ∃ L R : Fin n → Word t, Function.Injective L ∧ Function.Injective R ∧
      ∀ u, iid t P.z P.x P.y u * Blocks.keep L u.1 * Blocks.keep R u.2 =
        (2*n * mass P t a b) * target L R u := by
  let L := fun i j => decide (j ∈ S i)
  let R := fun i j => decide (j ∉ T i)
  have hl (i) : ones (L i) = S i := by ext; simp [ones,L]
  have hr (i) : zeros (R i) = T i := by ext; simp [zeros,R]
  have hinj : Function.Injective L := by
    intro i j he
    exact left_le hn h (by rw [← hl i,he,hl])
  have hinj' : Function.Injective R := by
    intro i j he
    exact right_le hn h (by rw [← hr i,he,hr])
  refine ⟨L,R,hinj,hinj',?_⟩
  have hpair (i j) :
      iid t P.z P.x P.y (L i,R j) = (2*n * mass P t a b) * target L R (L i,R j) := by
    rw [target_apply hinj hinj']
    split
    · rename_i hj
      have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      rw [mass_eq (by rw [hl,hr]; exact (h i j).mpr hj),hl,hr,ha,hb]
      field_simp
    · rename_i hj
      rw [mul_zero]
      by_contra he
      have := (support P.hz P.hx P.hy _ _).mp he
      rw [hl,hr] at this
      exact hj ((h i j).mp this)
  intro u
  by_cases hu : u.1 ∈ Set.range L ∧ u.2 ∈ Set.range R
  · obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hu
    rw [← show (L i,R j) = u from Prod.ext hi hj]
    simp [Blocks.keep,hpair i j]
  have he : u ∉ Set.range (edge L R) := by
    rintro ⟨s,rfl⟩
    exact hu ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
  rw [target,ite_eq_right he,mul_zero]
  by_cases hu' : u.1 ∈ Set.range L
  · simp [Blocks.keep,show u.2 ∉ Set.range R from fun hr => hu ⟨hu',hr⟩]
  · simp [Blocks.keep,hu']

theorem realize (hn : 3 ≤ n) (h : Design n t a b) (P : Law) :
    Win P n t (2*n * mass P t a b) := by
  obtain ⟨S,T,h,ha,hb⟩ := h
  obtain ⟨L,R,hl,hr,he⟩ := design_filter hn h ha hb P
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hv : value Prod.fst Prod.snd (target L R) (iid t P.z P.x P.y) =
      2*n * mass P t a b := by
    apply deterministic_value (iid_mem _ P.hz.le P.hx.le P.hy.le P.total) (target_mem hn hl hr)
      (a := Blocks.keep L) (b := Blocks.keep R) _ _
      (mul_pos (mul_pos (by norm_num) hn') (mass_pos _ _ _ _)) he
    all_goals intro i; unfold Blocks.keep; split <;> simp
  exact ⟨inferInstance,L,R,hl,hr,hv ▸ (optimum _ _ _ _).1⟩

omit [NeZero n] in
theorem win_le_best (w : Win P n t s) : s ≤ best P n :=
  le_csSup ⟨1,by rintro _ ⟨_,w'⟩; exact (win_bounds w').2⟩ ⟨t,w⟩

theorem win_sizes (hn : 3 ≤ n) (hs : 0 < s) (w : Win P n t s) :
    2*n ≤ (t+1).choose ((t+1)/2) := by
  obtain ⟨_,_,h,_⟩ := win_upper hs w
  exact two_levels hn h

end ATG.B.Crown
