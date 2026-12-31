module

public import ATG.A.Planar.Swap

/-! The two bottom corners lie one unit along rays from the origin.
Move the top corners out on those rays, and use the second phase to
close two diameters. The resulting upper and lower costs differ by
a quantity tending to zero. No convexity in the placements is used. -/

@[expose] public section
noncomputable section
namespace ATG.A.Network

def ray (s t : ℝ) : Point := (s * t / 2, t / 2)
def top (s : ℝ) : Point := (s / 2, 3 / 2)
def origin : Point := (0,0)
def center : Point := (0,1)

theorem along {s : ℝ} (hs : s^2 = 3) (t u : ℝ) :
    length (ray s t) (ray s u) = |t-u| := by
  unfold length ray
  dsimp
  rw [show (s*t/2-s*u/2)^2+(t/2-u/2)^2 = (t-u)^2 by
    linear_combination ((t-u)^2/4) * hs, Real.sqrt_sq_eq_abs]

theorem radius {s : ℝ} (hs : s^2 = 3) (t : ℝ) :
    length (ray s t) origin = |t| := by
  simpa [ray,origin] using along hs t 0

theorem diameter {s R : ℝ} (hs : s^2 = 3) (hR : 2 ≤ R) :
    length (ray s R) (ray s (-R)) = 2*R ∧
    semi (ray s R) (ray s (-R)) origin = length (ray s R) (ray s (-R)) := by
  rw [semi, along hs, radius hs, radius hs, abs_neg, abs_of_nonneg (by linarith : 0 ≤ R),
    abs_of_nonneg (by linarith : 0 ≤ R - -R)]
  constructor <;> ring

theorem vertical (s : ℝ) : length (top s) (ray s 1) = 1 := by
  unfold length top ray
  dsimp
  norm_num

theorem unit_triangle {s : ℝ} (hs : s^2 = 3) :
    semi (top s) (ray s 1) center = 3/2 := by
  rw [semi,vertical]
  unfold length top ray center
  dsimp
  norm_num [div_pow,hs]

def moveRoot (R : ℝ) : ℝ := Real.sqrt ((R-3/2)^2 + 3/4)
def closeRoot (R : ℝ) : ℝ := Real.sqrt ((R-1/2)^2 + 3/4)

theorem move_cost {s R : ℝ} (hs : s^2 = 3) (hR : 2 ≤ R) :
    semi (top s) (ray s 1) (ray s R) - length (top s) (ray s 1) =
      (moveRoot R + R - 2)/2 := by
  have h : length (top s) (ray s R) = moveRoot R := by
    unfold length top ray moveRoot
    dsimp
    congr 1
    linear_combination ((1-R)^2/4) * hs
  rw [semi,vertical,h,along hs,abs_of_nonpos (by linarith : 1-R ≤ 0)]
  ring

theorem close_cost {s R : ℝ} (hs : s^2 = 3) (hR : 2 ≤ R) :
    semi (ray s 1) (ray (-s) (-R)) origin = (closeRoot R + R + 1)/2 := by
  have h : length (ray s 1) (ray (-s) (-R)) = closeRoot R := by
    unfold length ray closeRoot
    dsimp
    congr 1
    linear_combination ((1-R)^2/4) * hs
  rw [semi,h,radius hs,radius (show (-s)^2 = 3 by simpa),abs_neg,
      abs_of_nonneg (by linarith : 0 ≤ R),abs_one]

theorem root_error {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 2 ≤ R ∧ moveRoot R + closeRoot R ≤ 2*R-2 + ε := by
  let R := 2 + 1/ε
  have hR : 2 ≤ R := le_add_of_nonneg_right (by positivity)
  have hh : (R-2)*ε = 1 := by unfold R; field_simp; ring
  have hu (x : ℝ) (hx : R-2 ≤ x) : Real.sqrt (x^2+3/4) ≤ x+ε/2 := by
    apply Real.sqrt_le_iff.mpr
    have hxe := mul_le_mul_of_nonneg_right hx hε.le
    exact ⟨by linarith, by nlinarith [sq_nonneg ε]⟩
  refine ⟨R,hR,?_⟩
  unfold moveRoot closeRoot
  linarith [hu (R-3/2) (by linarith), hu (R-1/2) (by linarith)]

def rectangleCharge (H : NetworkValue) (k : ℕ) :=
  charge H (walsh ℂ k) (top (-Real.sqrt 3)) (ray (-Real.sqrt 3) 1)
    (top (Real.sqrt 3)) (ray (Real.sqrt 3) 1)

theorem sandwich (H : NetworkValue) (k : ℕ) {R : ℝ} (hR : 2 ≤ R) :
    (Fintype.card (Word k) : ℝ) ^ (4*R) ≤ rectangleCharge H k *
      (Fintype.card (Word k) : ℝ) ^ (moveRoot R + closeRoot R + 2*R - 1) := by
  let s := Real.sqrt 3
  have hs : s^2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : (-s)^2 = 3 := by simpa
  have hl := diameter hn hR
  have hr := diameter hs hR
  have h₁ := swap_bound H k (ray (-s) R) (ray s R) (ray (-s) 1) (ray s 1)
    (ray s (-R)) (ray (-s) (-R))
  rw [crossing H unit_walsh _ _ _ _ origin hl.2 hr.2,hl.1,hr.1,show 2*R+2*R = 4*R by ring] at h₁
  have h₂ := shift_both H (walsh ℂ k) (top (-s)) (ray (-s) 1) (top s) (ray s 1)
    (ray (-s) R) (ray s R)
  rw [move_cost hs hR,move_cost hn hR] at h₂
  have h₃ := upper H (walsh ℂ k) (ray (-s) 1) (ray s (-R)) (ray s 1) (ray (-s) (-R)) origin
  have h₄ := close_cost hn hR
  rw [neg_neg] at h₄
  rw [close_cost hs hR,h₄] at h₃
  have hh := h₁.trans (mul_le_mul h₂ h₃ (charge_nonneg _ _ _ _ _ _)
    ((charge_nonneg _ _ _ _ _ _).trans h₂))
  rw [mul_assoc, ← Real.rpow_add (by positivity)] at hh
  convert hh using 3
  · rfl
  ring

theorem rectangle_exact (H : NetworkValue) (k : ℕ) :
    rectangleCharge H k = (Fintype.card (Word k) : ℝ) ^ (3:ℝ) := by
  let m : ℝ := Fintype.card (Word k)
  have hm : 1 ≤ m := by unfold m; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Fintype.card_pos (α := Word k)).ne'
  have hm' : 0 < m := by linarith
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hn : (-Real.sqrt 3)^2 = 3 := by simp
  apply le_antisymm
  · unfold rectangleCharge
    apply (upper _ _ _ _ _ _ center).trans
    rw [unit_triangle hn,unit_triangle hs]
    norm_num
  have he (ε : ℝ) (hε : 0 < ε) : m^(3-ε) ≤ rectangleCharge H k := by
    obtain ⟨R,hR,hr⟩ := root_error hε
    apply le_trans (Real.rpow_le_rpow_of_exponent_le hm
      (show 3-ε ≤ 4*R - (moveRoot R + closeRoot R + 2*R - 1) by linarith))
    rw [Real.rpow_sub hm', div_le_iff₀ (by positivity)]
    exact sandwich H k hR
  have ht : Filter.Tendsto (fun ε : ℝ => m^(3-ε)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (m^(3:ℝ))) := by
    simpa using (show ContinuousWithinAt (fun ε : ℝ => m^(3-ε)) (Set.Ioi 0) 0 by
      simp only [Real.rpow_def_of_pos hm']
      fun_prop).tendsto
  exact le_of_tendsto ht (Filter.eventually_of_mem self_mem_nhdsWithin he)

end ATG.A.Network
