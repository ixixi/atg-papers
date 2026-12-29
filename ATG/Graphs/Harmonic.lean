module

public import ATG.Graphs.Rotation

/-! Pairing complementary Walsh bases in powers of a harmonic four-point list. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A Finset Real

variable {k : ℕ} {f : Evaluation}

def harmonic : Matrix (ZMod 2) (Bool × ZMod 2) ℂ := Matrix.of fun x c =>
  if c.1 then (if x * c.2 = 0 then 1 else -1) else delta x c.2

def wordList {I K : Type} (n : ℕ) (X : Matrix K I ℂ) :
    Matrix (Fin n → K) (Fin n → I) ℂ :=
  Matrix.of fun x i => ∏ t, X (x t) (i t)

theorem wordList_tensor {I K : Type} [DecidableEq I]
    (n : ℕ) (X : Matrix K I ℂ) :
    listTensor (wordList n X) = coordinates n (listTensor X) := by
  funext i j z
  by_cases h : i = j
  · subst j
    simp [listTensor, wordList, coordinates]
  obtain ⟨t, ht⟩ := Function.ne_iff.mp h
  rw [listTensor, ite_eq_right h, coordinates]
  exact (prod_eq_zero (mem_univ t) (by simp [listTensor, ht])).symm

def multiplier (b : Bool) : ℂ := if b then 2⁻¹ else 1

theorem contract_bit (b : Bool) (x y : ZMod 2) :
    multiplier b * ∑ z, harmonic x (b,z) * harmonic z (b,y) = delta x y ∧
      (∑ z, harmonic x (b,z) * harmonic z (!b,y)) = if x*y = 0 then 1 else -1 := by
  have hh : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  have sum₂ (g : ZMod 2 → ℂ) : ∑ z, g z = g 0 + g 1 := by
    have he : (univ : Finset (ZMod 2)) = {0,1} := by
      ext z
      simpa using hh z
    rw [he]
    simp
  cases b <;> rcases hh x with rfl|rfl <;> rcases hh y with rfl|rfl <;>
    norm_num [sum₂, multiplier, harmonic, delta]

theorem sign_product (g : Fin k → ZMod 2) (s : Finset (Fin k)) :
    (∏ t ∈ s, if g t = 0 then (1:ℂ) else -1) =
      if ∑ t ∈ s, g t = 0 then 1 else -1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, ih]
    have hh : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases hh (g i) with hx|hx <;> rcases hh (∑ t ∈ s, g t) with hy|hy <;>
      simp [hx,hy,CharTwo.add_self_eq_zero]

def assign (i : (Word k ⊕ Word k) × (Fin k → Bool)) :
    (Fin k → Bool × ZMod 2) × Bool :=
  match i.1 with
  | .inl y => (fun t => (i.2 t, y t), false)
  | .inr y => (fun t => (!(i.2 t), y t), true)

theorem assign_injective : Function.Injective (assign (k := k)) := by
  rintro ⟨x|x,b⟩ ⟨y|y,c⟩ h <;> simp [assign, funext_iff] at h ⊢
  all_goals exact ⟨fun i => (h i).2, fun i => (h i).1⟩

def normalize (i : (Word k ⊕ Word k) × (Fin k → Bool)) : ℂ :=
  match i.1 with
  | .inl _ => ∏ t, multiplier (i.2 t)
  | .inr _ => 1

def changeBasis (b : Fin k → Bool) (x z : Word k) : ℂ :=
  ∏ t, harmonic (x t) (b t, z t)

theorem contract_word (i : Word k ⊕ Word k) (b : Fin k → Bool) (x : Word k) :
    normalize (i,b) * ∑ z, changeBasis b x z *
      wordList k harmonic z (assign (i,b)).1 = twoBases ℂ k x i := by
  cases i with
  | inl y =>
    have hs := Fintype.prod_sum (κ := fun _ : Fin k => ZMod 2)
      (fun t z => harmonic (x t) (b t,z) * harmonic z (b t,y t))
    simp only [prod_mul_distrib] at hs
    simp only [changeBasis, normalize, wordList, assign, Matrix.of_apply,
      ← hs]
    rw [← prod_mul_distrib]
    simp only [fun t => (contract_bit (b t) (x t) (y t)).1]
    by_cases he : x = y
    · subst y
      simp [twoBases,delta]
    obtain ⟨t,ht⟩ := Function.ne_iff.mp he
    rw [prod_eq_zero (mem_univ t) (by simp [delta,ht])]
    simp [twoBases, he]
  | inr y =>
    have hs := Fintype.prod_sum (κ := fun _ : Fin k => ZMod 2)
      (fun t z => harmonic (x t) (b t,z) * harmonic z (!(b t),y t))
    simp only [prod_mul_distrib] at hs
    simp only [changeBasis, normalize, wordList, assign, Matrix.of_apply, one_mul,
      ← hs, fun t => (contract_bit (b t) (x t) (y t)).2]
    simpa [twoBases, walsh] using sign_product (fun t => x t * y t) univ

theorem harmonic_positive (hf : LocalRules f) : 0 < f (listTensor harmonic) := by
  refine zero_lt_one.trans_le (one_le_price hf.1 hf.2.2 ?_)
  intro h
  have he := congrFun (congrFun (congrFun h (false,0)) (false,0)) 0
  simp [listTensor, harmonic, delta] at he

/-- Both orientations of each complementary pair are retained, using a two-valued
wire. This avoids choosing a representative and gives the same net cost. -/
theorem harmonic_pairing (hf : LocalRules f) (hp : Multiplicative f) (n : ℕ) :
    bits (f (listTensor (twoBases ℂ n))) + n ≤
      n * bits (f (listTensor harmonic)) + 1 := by
  have he : f (listTensor (wordList n harmonic)) = f (listTensor harmonic) ^ n := by
    rw [wordList_tensor, power_value hf hp]
  have ht := covered_columns hf hp (wordList n harmonic) (twoBases ℂ n)
    assign assign_injective normalize changeBasis contract_word
    (by rw [he]; exact pow_pos (harmonic_positive hf) _)
    (twoBases_positive hf.1 hf.2.2 n)
  rw [he,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,
    logb_pow,logb_self_eq_one (by norm_num : (1:ℝ) < 2)] at ht
  unfold bits at ht ⊢
  rw [logb_pow] at ht
  linarith

theorem harmonic_gap (hf : Planar f) :
    0.00282625 < bits (f (listTensor harmonic)) - 5/2 := by
  have h := harmonic_pairing hf.1 hf.2.1 64
  have g := planar_excess hf (show 0 < 64 by norm_num)
  norm_num only [Nat.cast_ofNat] at h g
  linarith [excess64_bound]

end ATG.Graphs
