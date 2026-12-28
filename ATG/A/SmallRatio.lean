module

public import ATG.A.SizeRule

/-! The only possible rational ratio of two probe radicals below
the first size bound comes from the reduced fraction 3/2. -/

@[expose] public section
noncomputable section
namespace ATG.A

def LevelData (M : ℕ) (t : ℝ) (c : ℤ) :=
  0 < t ∧ t ≤ 1 ∧ c ≠ 0 ∧ c.natAbs ≤ M ∧ ∃ r : ℤ, (c:ℝ) * t = r

theorem natAbs_real (z : ℤ) : (z.natAbs:ℝ) = |(z:ℝ)| := by
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]

theorem level_fraction {M : ℕ} {t : ℝ} {c : ℤ} (hd : LevelData M t c) :
    ∃ r : ℕ, 0 < r ∧ r ≤ c.natAbs ∧ t = (r:ℝ) / c.natAbs := by
  obtain ⟨ht,ht',hc,_,r,hr⟩ := hd
  have h₁ : (r.natAbs:ℝ) = t * c.natAbs := by
    rw [natAbs_real,natAbs_real,← hr,abs_mul,abs_of_pos ht,mul_comm]
  have h₂ : 0 < (c.natAbs:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hc
  refine ⟨r.natAbs,?_,?_,(eq_div_iff h₂.ne').mpr h₁.symm⟩
  · have h : (0:ℝ) < r.natAbs := by rw [h₁]; positivity
    exact_mod_cast h
  have h := h₁.le.trans (mul_le_of_le_one_left h₂.le ht')
  exact_mod_cast h

theorem reduced_ratio {h q : ℕ} (hq : 0 < q) (hcop : h.Coprime q)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (ht' : ∃ v : ℚ, t = (v:ℝ)) (hu' : ∃ v : ℚ, u = (v:ℝ))
    (hr : ∃ v : ℚ, t ^ ((h:ℝ)/q) / u ^ ((h:ℝ)/q) = (v:ℝ)) :
    ∃ a b : ℕ, 0 < b ∧ a.Coprime b ∧ t/u = ((a:ℝ)/b)^q := by
  obtain ⟨x,hx⟩ := ht'
  obtain ⟨y,hy⟩ := hu'
  obtain ⟨v,hv⟩ := hr
  let z := x/y
  have hz : (z:ℝ) = t/u := by rw [show z = x/y from rfl,Rat.cast_div,← hx,← hy]
  have hh : (v:ℝ)^q = (z:ℝ)^h := by
    rw [hz,← hv,← Real.div_rpow ht.le hu.le,← Real.rpow_mul_natCast (by positivity),
      div_mul_cancel₀ _ (by exact_mod_cast hq.ne'),Real.rpow_natCast]
  let w := v^(h.gcdA q) * z^(h.gcdB q)
  have hw : (w:ℝ)^q = t/u := by
    have he := Nat.gcd_eq_gcd_ab h q
    rw [hcop.gcd_eq_one,Nat.cast_one] at he
    have hn : (z:ℝ) ≠ 0 := by rw [hz]; positivity
    unfold w
    rw [Rat.cast_mul,Rat.cast_zpow,Rat.cast_zpow,mul_pow]
    rw [← zpow_natCast,← zpow_natCast _ q,← zpow_mul',← zpow_mul',
      zpow_mul, zpow_natCast,hh,← zpow_natCast (z:ℝ) h,← zpow_mul,
      ← zpow_add₀ hn,← he,zpow_one,hz]
  have hw' : 0 < (w:ℝ) := by
    have h₁ : 0 < (v:ℝ) := by rw [← hv]; positivity
    have h₂ : 0 < (z:ℝ) := by rw [hz]; positivity
    unfold w
    rw [Rat.cast_mul,Rat.cast_zpow,Rat.cast_zpow]
    positivity
  refine ⟨w.num.natAbs,w.den,w.den_pos,w.reduced,?_⟩
  have hn : (0:ℝ) ≤ w.num := by
    exact_mod_cast Rat.num_nonneg.mpr ((Rat.cast_nonneg (K := ℝ)).mp hw'.le)
  rw [natAbs_real,abs_of_nonneg hn,← Rat.cast_def,hw]

theorem small_ratio {h q M : ℕ} (hq : 0 < q) (hcop : h.Coprime q)
    (hm : M < 2^q) {t u : ℝ} {c d : ℤ} (ht : LevelData M t c) (hu : LevelData M u d)
    (htu : u < t) (hr : ∃ v : ℚ, t ^ ((h:ℝ)/q) / u ^ ((h:ℝ)/q) = (v:ℝ)) :
    t/u = ((3:ℝ)/2)^q := by
  obtain ⟨r,hrp,hrm,htr⟩ := level_fraction ht
  obtain ⟨s,hsp,hsn,hus⟩ := level_fraction hu
  have hm₁ := ht.2.2.2.1
  have hm₂ := hu.2.2.2.1
  have hm₃ := hrp.trans_le hrm
  have hm₄ := hsp.trans_le hsn
  obtain ⟨a,b,hb,hcop',he⟩ := reduced_ratio hq hcop ht.1 hu.1
    ⟨(r:ℚ)/c.natAbs,by simpa using htr⟩ ⟨(s:ℚ)/d.natAbs,by simpa using hus⟩ hr
  have hx : (r*d.natAbs)*b^q = (s*c.natAbs)*a^q := by
    have hh : ((r:ℝ)*d.natAbs) / ((s:ℝ)*c.natAbs) = ((a:ℝ)/b)^q := by
      rw [← he,htr,hus]
      field_simp
    rw [div_pow,div_eq_div_iff (by positivity) (by positivity),mul_comm ((a:ℝ)^q)] at hh
    exact_mod_cast hh
  have ha : a^q ≤ r*d.natAbs :=
    Nat.le_of_dvd (by positivity) ((hcop'.pow q q).dvd_of_dvd_mul_right (hx.symm ▸ dvd_mul_left _ _))
  have ha' : a < 4 := by
    apply (Nat.pow_lt_pow_iff_left hq.ne').mp
    refine ha.trans_lt ?_
    rw [show 4 = 2*2 from rfl,mul_pow]
    exact Nat.mul_lt_mul_of_lt_of_lt ((hrm.trans hm₁).trans_lt hm) (hm₂.trans_lt hm)
  have hb' : b < a := by
    have h₁ : (1:ℝ)^q < ((a:ℝ)/b)^q := by rw [one_pow,← he]; exact (one_lt_div hu.1).mpr htu
    have h₂ := (pow_lt_pow_iff_left₀ zero_le_one (by positivity) hq.ne').mp h₁
    exact_mod_cast (one_lt_div (by positivity)).mp h₂
  have halt : a < 2*b := by
    have h₁ : t/u ≤ (M:ℝ) := by
      rw [hus,div_div_eq_mul_div]
      apply (div_le_iff₀ (by positivity)).mpr
      have h₃ : (d.natAbs:ℝ) ≤ (M:ℝ)*s := by exact_mod_cast (show d.natAbs ≤ M*s by nlinarith)
      exact (mul_le_of_le_one_left (by positivity) ht.2.1).trans h₃
    rw [he] at h₁
    have h₂ : ((a:ℝ)/b)^q < (2:ℝ)^q := h₁.trans_lt (by exact_mod_cast hm)
    exact_mod_cast (div_lt_iff₀ (by positivity)).mp
      ((pow_lt_pow_iff_left₀ (by positivity) (by positivity) hq.ne').mp h₂)
  rw [show a = 3 by omega,show b = 2 by omega] at he
  simpa using he

end ATG.A
