module

public import ATG.A.Sparse
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! A counting proof of existence of sparse supports. -/

@[expose] public section
noncomputable section

namespace ATG.A

open Finset

variable {m r R d i : ℕ}

abbrev Draws (m R d : ℕ) := Fin m → Fin d → Fin R

/-- Every sample at the selected columns lies in the selected rows. -/
def trapped (d : ℕ) (J : Finset (Fin m)) (K : Finset (Fin R)) :
    Finset (Draws m R d) :=
  Fintype.piFinset fun j => if j ∈ J then Fintype.piFinset fun _ => K else univ

theorem card_trapped (d : ℕ) {J : Finset (Fin m)} {K : Finset (Fin R)}
    (hJ : J.card = i) (hK : K.card = i) :
    (trapped d J K).card = i ^ (d * i) * R ^ (d * (m - i)) := by
  unfold trapped
  rw [Fintype.card_piFinset]
  simp only [apply_ite Finset.card, card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_piFinset_const, hK]
  rw [prod_ite, filter_mem_eq_inter, univ_inter, ← sdiff_eq_filter, prod_const,
    prod_const, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hJ,
    pow_mul, pow_mul]

theorem trapped_fraction (hR : 0 < R) (d : ℕ) {J : Finset (Fin m)} {K : Finset (Fin R)}
    (hJ : J.card = i) (hK : K.card = i) :
    ((trapped d J K).card : ℝ) / Fintype.card (Draws m R d) =
      (i / (R : ℝ)) ^ (d * i) := by
  have hi : i ≤ m := by simpa [hJ] using J.card_le_univ
  rw [card_trapped d hJ hK]
  simp only [Draws, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
  rw [← pow_mul, show d * m = d * i + d * (m - i) by rw [← Nat.mul_add, Nat.add_sub_of_le hi],
    pow_add, div_pow, mul_div_mul_right _ _ (by positivity)]

def obstructions (m R d i : ℕ) : Finset (Draws m R d) :=
  (powersetCard i (univ : Finset (Fin m))).biUnion fun J =>
    (powersetCard i (univ : Finset (Fin R))).biUnion fun K => trapped d J K

theorem card_obstructions (m R d i : ℕ) :
    (obstructions m R d i).card ≤
      m.choose i * (R.choose i * (i ^ (d * i) * R ^ (d * (m - i)))) := by
  unfold obstructions
  refine card_biUnion_le.trans ?_
  have aux (n a : ℕ) (f : Finset (Fin n) → ℕ)
      (h : ∀ J, J.card = i → f J ≤ a) :
      ∑ J ∈ powersetCard i univ, f J ≤ n.choose i * a := by
    simpa [card_powersetCard] using sum_le_card_nsmul (powersetCard i univ) f a
      (fun J hJ => h J (mem_powersetCard.mp hJ).2)
  refine aux _ _ _ (fun J hJ => card_biUnion_le.trans (aux _ _ _ ?_))
  intro K hK
  exact (card_trapped d hJ hK).le

def support (ω : Draws m R d) (j : Fin m) := univ.image (ω j)

theorem strict_of_avoid {ω : Draws m R d} (hr : r ≤ R)
    (h : ω ∉ (range r).biUnion (fun k => obstructions m R d (k+1))) :
    ∀ J : Finset (Fin m), 0 < J.card → J.card ≤ r → J.card < (J.biUnion (support ω)).card := by
  intro J hpos hJ
  by_contra! he
  obtain ⟨K, hsub, -, hcard⟩ := exists_subsuperset_card_eq (subset_univ _) he
    (show J.card ≤ (univ : Finset (Fin R)).card by simpa using hJ.trans hr)
  apply h
  refine mem_biUnion.mpr ⟨J.card - 1, mem_range.mpr (by omega), ?_⟩
  rw [Nat.sub_add_cancel hpos]
  unfold obstructions
  refine mem_biUnion.mpr ⟨J, by simp, mem_biUnion.mpr ⟨K, by simp [hcard], ?_⟩⟩
  apply Fintype.mem_piFinset.mpr
  intro j
  split
  next hj =>
    exact Fintype.mem_piFinset.mpr fun k =>
      hsub (mem_biUnion.mpr ⟨j, hj, mem_image_of_mem _ (mem_univ k)⟩)
  next => exact mem_univ _

theorem hall_of_avoid {ω : Draws m R d} (hr : r ≤ R)
    (h : ω ∉ (range r).biUnion (fun k => obstructions m R d (k+1))) :
    HallUpTo r (support ω) := by
  intro J hJ
  by_cases hj : 0 < J.card
  · exact (strict_of_avoid hr h J hj hJ).le
  · omega

theorem choose_estimate {i n : ℕ} (h : i ≤ n) :
    (n.choose i : ℝ) ≤ (Real.exp 1 / i * n) ^ i := by
  obtain rfl | hi := i.eq_zero_or_pos
  · simp
  have hn : (0:ℝ) < n := by exact_mod_cast hi.trans_le h
  have h₁ : (i / (n:ℝ)) ^ i * n.choose i ≤ (i / (n:ℝ) + 1)^n := by
    rw [add_pow]
    simpa using single_le_sum
      (f := fun j => (i / (n:ℝ)) ^ j * 1 ^ (n-j) * n.choose j)
      (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le h))
  have h₂ : (i / (n:ℝ) + 1)^n ≤ Real.exp 1 ^ i := by
    apply le_trans (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _)
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow,
      Real.log_exp, Real.log_exp]
    exact le_of_eq (by field_simp)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (i / (n:ℝ)) ^ i)
  rw [← mul_pow]
  convert h₁.trans h₂ using 2
  field_simp

theorem one_size_bound {p : ℕ} (hi : 0 < i) (him : i ≤ m)
    (hiR : 8 * i ≤ R) (hm : 16 * m ≤ R * 8 ^ p) :
    (m.choose i : ℝ) * R.choose i * (i / (R : ℝ)) ^ ((p + 2) * i) ≤ (1 / 2 : ℝ) ^ i := by
  have hi' : 0 < (i : ℝ) := by exact_mod_cast hi
  have hR : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have h₁ : (i : ℝ) / R ≤ 1 / 8 := by
    have h : 8 * (i : ℝ) ≤ R := by exact_mod_cast hiR
    rw [div_le_iff₀ hR]
    linarith
  have h₂ : (m : ℝ) / R * (1 / 8 : ℝ) ^ p ≤ 1 / 16 := by
    have h : 16 * (m : ℝ) ≤ R * 8 ^ p := by exact_mod_cast hm
    rw [div_pow, one_pow]
    field_simp
    linarith
  have he : Real.exp 1 ^ 2 ≤ 8 := by
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have h₃ : (Real.exp 1 / i * m) * (Real.exp 1 / i * R) *
      (i / (R : ℝ)) ^ (p + 2) ≤ 1 / 2 := by
    calc
      _ = (Real.exp 1) ^ 2 * (m / (R : ℝ) * (i / (R : ℝ)) ^ p) := by
          rw [pow_add]
          field_simp
      _ ≤ 8 * (1 / 16 : ℝ) := by
        refine mul_le_mul he ?_ (by positivity) (by norm_num)
        exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ p)
          (by positivity)) h₂
      _ = _ := by norm_num
  rw [pow_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h₃ i)
  rw [mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (choose_estimate him) (choose_estimate (show i ≤ R by omega))
      (by positivity) (by positivity)) (by positivity)

theorem fraction_obstructions {p : ℕ} (hi : 0 < i) (him : i ≤ m)
    (hiR : 8 * i ≤ R) (hm : 16 * m ≤ R * 8 ^ p) :
    ((obstructions m R (p + 2) i).card : ℝ) / Fintype.card (Draws m R (p + 2)) ≤
      (1 / 2 : ℝ) ^ i := by
  have hR : 0 < R := by omega
  obtain ⟨J, -, hJ⟩ := exists_subset_card_eq
    (show i ≤ (univ : Finset (Fin m)).card by simpa using him)
  obtain ⟨K, -, hK⟩ := exists_subset_card_eq
    (show i ≤ (univ : Finset (Fin R)).card by simp; omega)
  have h := card_obstructions m R (p+2) i
  rw [← card_trapped (p+2) hJ hK, ← mul_assoc] at h
  refine le_trans ?_ (one_size_bound hi him hiR hm)
  rw [← trapped_fraction hR (p+2) hJ hK, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem finite_half_sum (n : ℕ) :
    ∑ k ∈ range n, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring

theorem sparse_support {p : ℕ} (hr : 0 < r) (hrm : r ≤ m)
    (hrR : 8 * r ≤ R) (hm : 16 * m ≤ R * 8 ^ p) :
    ∃ s : Fin m → Finset (Fin R), HallUpTo r s ∧ ∀ j, (s j).card ≤ p + 2 := by
  let bad := fun k => obstructions m R (p + 2) (k+1)
  let n := Fintype.card (Draws m R (p + 2))
  have hR : 0 < R := by omega
  have hn : 0 < (n : ℝ) := by
    simp only [n, Fintype.card_fun, Fintype.card_fin]
    positivity
  have hsum : (((range r).biUnion bad).card : ℝ) / n < 1 := by
    calc
      _ ≤ (↑(∑ k ∈ range r, (bad k).card) : ℝ) / n :=
        div_le_div_of_nonneg_right (by exact_mod_cast card_biUnion_le) hn.le
      _ = ∑ k ∈ range r, ((bad k).card : ℝ) / n := by simp only [div_eq_mul_inv, Nat.cast_sum, sum_mul]
      _ ≤ ∑ k ∈ range r, (1 / 2 : ℝ) ^ (k + 1) := by
        refine sum_le_sum fun k hk => ?_
        have hk' := mem_range.mp hk
        exact fraction_obstructions (by omega) (by omega) (by omega) hm
      _ < 1 := by rw [finite_half_sum]; exact sub_lt_self _ (by positivity)
  have hlt := (div_lt_one hn).mp hsum
  have hs : ((range r).biUnion bad).card < (univ : Finset (Draws m R (p + 2))).card := by
    rw [card_univ]
    exact_mod_cast hlt
  obtain ⟨ω, -, hω⟩ := exists_mem_notMem_of_card_lt_card hs
  refine ⟨support ω, hall_of_avoid (by omega) hω, fun j => ?_⟩
  exact card_image_le.trans (by simp)

def degree (r m : ℕ) := 1 + ⌈(Real.logb 2 ((m : ℝ) / r) + 4) / 3⌉₊

theorem degree_bound (hr : 0 < r) (hrm : r ≤ m) :
    ∃ p : ℕ, degree r m = p + 2 ∧ 16 * m ≤ 8 * r * 8 ^ p := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hr.trans_le hrm
  let L := Real.logb 2 ((m : ℝ) / r)
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num)
    ((one_le_div hr').mpr (by exact_mod_cast hrm))
  have hc := Nat.le_ceil ((L + 4) / 3)
  generalize he : ⌈(L + 4) / 3⌉₊ = n at hc
  cases n with
  | zero => norm_num at hc; linarith
  | succ p =>
    refine ⟨p, ?_, ?_⟩
    · change 1 + ⌈(L + 4) / 3⌉₊ = p + 2
      omega
    · push_cast at hc
      have h : (m : ℝ) / r ≤ (2 : ℝ) ^ (↑(3 * p + 3 : ℕ) - (4 : ℝ)) := by
        apply (Real.logb_le_iff_le_rpow (by norm_num) (div_pos hm' hr')).mp
        push_cast
        change L ≤ _
        linarith
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast,
        pow_add, pow_mul, show (4 : ℝ) = ↑(4 : ℕ) by norm_num, Real.rpow_natCast] at h
      norm_num at h
      have h' := (div_le_iff₀ hr').mp h
      have : 16 * (m : ℝ) ≤ 8 * r * (8 : ℝ) ^ p := by linarith
      exact_mod_cast this

theorem degree_positive (hr : 0 < r) (hrm : r ≤ m) :
    3 ≤ degree r m := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hl : 0 ≤ Real.logb 2 ((m:ℝ) / r) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hr').mpr (by exact_mod_cast hrm))
  have hc := Nat.le_ceil ((Real.logb 2 ((m:ℝ) / r) + 4) / 3)
  unfold degree
  have hs : (1:ℝ) < (⌈(Real.logb 2 ((m:ℝ) / r) + 4) / 3⌉₊:ℝ) := by linarith
  have ht : 1 < ⌈(Real.logb 2 ((m:ℝ) / r) + 4) / 3⌉₊ := by exact_mod_cast hs
  omega

end ATG.A
