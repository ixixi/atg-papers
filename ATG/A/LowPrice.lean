module

public import ATG.A.PriceGap
public import ATG.A.Sampling
public import ATG.Foundations.Wire
public import Mathlib.Analysis.MeanInequalities

/-! A single rational realization with uniformly bounded price. -/

@[expose] public section
noncomputable section

namespace ATG.A

open Finset

variable {r m R d : ℕ} {f : Evaluation}

theorem uniform_value_pos (hr : 0 < r) (hrm : r ≤ m)
    (hm : MonotoneLocal f) (hw : WireLaw f)
    {A : Matrix (Fin r) (Fin m) ℚ} (hA : Uniform A) : 0 < value f A := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  apply lt_of_lt_of_le zero_lt_one
  apply one_le_price hm hw
  intro hz
  have hz' : extend ℂ A = 0 := by
    ext i j
    have h := congrFun (congrFun (congrFun hz j) j) i
    simpa [columns] using h
  have ha := (uniform_extend_iff ℂ A).mpr hA (Fin.castLEEmb hrm)
  simp [hz', minor] at ha

def rowSupport (S : Matrix (Fin R) (Fin m) ℚ) (i : Fin R) :=
  univ.filter fun j => S i j ≠ 0

def contribution (P : Matrix (Fin r) (Fin R) ℚ) (S : Matrix (Fin R) (Fin m) ℚ)
    (i : Fin R) : Triple (Fin m) (Fin m) (Fin r) :=
  fun x y z => if x = y then (P z i : ℂ) * S i x else 0

theorem contribution_image (P : Matrix (Fin r) (Fin R) ℚ) (S : Matrix (Fin R) (Fin m) ℚ)
    (i : Fin R) :
    localImage (fun x j => delta x j.val * (S i x : ℂ)) (fun y j => delta y j.val)
      (fun z _ => (P z i : ℂ)) (wire (rowSupport S i)) = contribution P S i := by
  funext x y z
  simp only [localImage, wire, delta, Fintype.sum_unique, mul_ite, mul_zero,
    mul_one, sum_ite_eq, mem_univ, ite_true]
  rw [← sum_subtype (rowSupport S i) (fun _ => Iff.rfl)
    (fun j => (if x = j then (1 : ℂ) else 0) * S i x *
      ((if y = j then (1 : ℂ) else 0) * P z i))]
  by_cases h : S i x = 0
  · simp [h, contribution]
  · by_cases hxy : x = y
    · subst y
      simp [ite_mul, rowSupport, h, contribution, mul_comm]
    · simp [ite_mul, rowSupport, contribution, hxy]

theorem sum_contributions (P : Matrix (Fin r) (Fin R) ℚ) (S : Matrix (Fin R) (Fin m) ℚ) :
    columns (extend ℂ (P * S)) = ∑ i, contribution P S i := by
  funext x y z
  by_cases h : x = y <;>
    simp [contribution, h, columns, extend, Matrix.mul_apply]

theorem row_bound (hm : MonotoneLocal f) (ha : AdditiveBlocks f) (hw : WireLaw f)
    (P : Matrix (Fin r) (Fin R) ℚ) (S : Matrix (Fin R) (Fin m) ℚ) :
    value f (P * S) ≤ ∑ i, ((rowSupport S i).card : ℝ) ^ (2 / 3 : ℝ) := by
  unfold value
  rw [sum_contributions]
  refine (price_sum_le hm ha hw _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← contribution_image]
  apply le_trans (hm _ _ _ _)
  rw [hw, Fintype.card_coe]

theorem count_support (S : Matrix (Fin R) (Fin m) ℚ)
    (hd : ∀ j, (univ.filter (fun i => S i j ≠ 0)).card ≤ d) :
    ∑ i, (rowSupport S i).card ≤ m * d := by
  calc
    _ = ∑ j, (univ.filter (fun i => S i j ≠ 0)).card := by
      simp only [rowSupport, card_filter]
      exact sum_comm
    _ ≤ ∑ _j : Fin m, d := sum_le_sum (fun j _ => hd j)
    _ = _ := by simp

theorem holder_count (a : Fin R → ℕ) (h : ∑ i, a i ≤ m * d) :
    ∑ i, (a i : ℝ) ^ (2 / 3 : ℝ) ≤
      (R : ℝ) ^ (1 / 3 : ℝ) * ((m : ℝ) * d) ^ (2 / 3 : ℝ) := by
  have hp : Real.HolderConjugate 3 (3 / 2) := by rw [Real.holderConjugate_iff]; norm_num
  have hh := Real.inner_le_Lp_mul_Lq_of_nonneg univ (f := fun _ : Fin R => (1 : ℝ))
    (g := fun i => (a i : ℝ) ^ (2 / 3 : ℝ)) hp (by intros; norm_num) (by intros; positivity)
  have he (i) : ((a i : ℝ) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = a i := by
    rw [← Real.rpow_mul (by positivity)]
    norm_num
  simp only [one_mul, Real.one_rpow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, he, show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_
    (by norm_num)) (by positivity))
  exact_mod_cast h

theorem sparse_price (hm : MonotoneLocal f) (ha : AdditiveBlocks f) (hw : WireLaw f)
    (P : Matrix (Fin r) (Fin R) ℚ) (S : Matrix (Fin R) (Fin m) ℚ)
    (hd : ∀ j, (univ.filter (fun i => S i j ≠ 0)).card ≤ d) :
    value f (P * S) ≤ (R : ℝ) ^ (1 / 3 : ℝ) * ((m : ℝ) * d) ^ (2 / 3 : ℝ) :=
  (row_bound hm ha hw P S).trans (holder_count _ (count_support S hd))

def baseline (r m : ℕ) : ℝ := Real.logb 2 m + Real.logb 2 r / 2

theorem bits_sparse_bound (hr : 0 < r) (hm : 0 < m) (hd : 0 < d) {a : ℝ}
    (ha : 0 < a) (hb : a ≤ ((8 * r : ℕ) : ℝ) ^ (1 / 3 : ℝ) *
      ((m : ℝ) * d) ^ (2 / 3 : ℝ)) :
    bits a ≤ baseline r m + 3 / 2 + Real.logb 2 d := by
  unfold bits baseline
  refine le_trans (mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le
    (by norm_num : 1 < (2 : ℝ)) ha hb) (by norm_num : (0 : ℝ) ≤ 3 / 2)) ?_
  push_cast
  rw [Real.logb_mul (by positivity) (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  push_cast
  linarith

/-- Choose the support even before prescribing separate infinite sets of
allowed entries. -/
theorem low_price_pair (hr : 0 < r) (hrm : r ≤ m) :
    ∃ s : Fin m → Finset (Fin (8 * r)), (∀ j, (s j).card ≤ degree r m) ∧
    ∀ D : Slot r m (8 * r) → Set ℚ, (∀ i, (D i).Infinite) →
    ∃ (P : Matrix (Fin r) (Fin (8 * r)) ℚ) (S : Matrix (Fin (8 * r)) (Fin m) ℚ),
      (∀ i j, P i j ∈ D (.inl (i, j))) ∧
      (∀ i j, i ∈ s j → S i j ∈ D (.inr (i, j))) ∧
      (∀ i j, i ∉ s j → S i j = 0) ∧ Uniform (P * S) ∧
      ∀ f : Evaluation, MonotoneLocal f → AdditiveBlocks f → WireLaw f →
        0 < value f (P * S) ∧
        bits (value f (P * S)) ≤ baseline r m + 3 / 2 + Real.logb 2 (degree r m) := by
  obtain ⟨p, hp, hm⟩ := degree_bound hr hrm
  obtain ⟨s, hs, hd⟩ := sparse_support hr hrm le_rfl hm
  rw [← hp] at hd
  refine ⟨s, hd, ?_⟩
  intro D hD
  obtain ⟨P, S, hP, hS, hz, hu⟩ := sparse_realization hs D hD
  refine ⟨P, S, hP, hS, hz, hu, ?_⟩
  intro f hmon ha hw
  have hpos := uniform_value_pos hr hrm hmon hw hu
  have hd' : 0 < degree r m := by omega
  refine ⟨hpos, bits_sparse_bound hr (hr.trans_le hrm) hd' hpos
    (sparse_price hmon ha hw P S ?_)⟩
  intro j
  refine (card_le_card ?_).trans (hd j)
  intro i hi
  by_contra hn
  exact (mem_filter.mp hi).2 (hz i j hn)

/-- The matrix is fixed before the direction. An estimate for a direction
is a separate input to the final implication. -/
theorem direction_transfer (hr : 0 < r) (hrm : r ≤ m) :
    ∃ A : Matrix (Fin r) (Fin m) ℚ, Uniform A ∧
    ∀ V : Matrix (Fin r) (Fin m) ℚ,
    ∀ N : Matrix (Fin r) (Fin m) ℝ → ℝ,
    (∀ (u : ℝ), 0 ≤ u → N (u • extend ℝ V) = u * N (extend ℝ V)) →
    ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ (∃ t : ℚ, 0 < t ∧ (t : ℝ) < δ) ∧
    ∀ t : ℚ, 0 < t → (t : ℝ) < δ →
      (∀ u : ℝ, 0 ≤ u → u ≤ (t : ℝ) →
        SameSigns (extend ℝ A) (extend ℝ A + u • extend ℝ V) ∧
        N ((extend ℝ A + u • extend ℝ V) - extend ℝ A) < ε) ∧
      Uniform (extend ℂ (A + t • V)) ∧
      ∀ f : Evaluation, MonotoneLocal f → AdditiveBlocks f → WireLaw f →
      ∀ g : ℝ, 0 < g → 0 < value f V →
      baseline r m + 3 / 2 + Real.logb 2 (degree r m) + g ≤ bits (value f V) →
      0 < value f (A + t • V) ∧
      jump g ≤ bits (value f (A + t • V)) - bits (value f A) := by
  obtain ⟨s, -, hpair⟩ := low_price_pair hr hrm
  obtain ⟨P, S, -, -, -, hu, hlow⟩ := hpair (fun _ => Set.univ) (fun _ => Set.infinite_univ)
  refine ⟨P * S, hu, ?_⟩
  intro V N hN ε hε
  obtain ⟨δ, hd, hδε, hq, hs⟩ := simultaneous_perturbation hu V N hN hε
  refine ⟨δ, hd, hδε, hq, ?_⟩
  intro t ht htd
  obtain ⟨hseg, hc, hprice⟩ := hs t ht htd
  refine ⟨hseg, hc, ?_⟩
  intro f hm ha hw g hg hv hb
  obtain ⟨hp, h⟩ := hlow f hm ha hw
  exact hprice f hm ha hp hv g hg (by linarith)

end ATG.A
