module

public import ATG.A.SizeRule
public import ATG.A.RationalCollision

/-! Explicit one-block collisions at the critical size, including the
option of adding zero columns to reach the same total size. -/

@[expose] public section
noncomputable section
namespace ATG.A
open Finset

theorem padded_block (r m z : ℕ) (hr : 0 < r) (hm : r ≤ m) :
    ∃ (U V : Bool → ℕ) (W : Matrix (Labels U) (Labels V) ℚ)
      (p : Finset (Labels V) → ℝ),
      OptimalMix (W.map (Rat.castHom ℂ)) (1/2) p ∧ Fintype.card (Labels V) = m+z ∧
      positiveLevels p = {(r:ℝ)/m} ∧ (levelSet p ((r:ℝ)/m)).card = m ∧
      levelRank (W.map (Rat.castHom ℂ)) p ((r:ℝ)/m) = r ∧
      ∀ s, probe p s = (m:ℝ) * ((r:ℝ) / m) ^ s := by
  let U := fun b : Bool => if b then r else 0
  let V := fun b : Bool => if b then m else z
  obtain ⟨W,p,hp,h⟩ := realize_blocks V U (by intro b; cases b <;> simp [U,V,hm])
  have hp' : (0:ℝ) < m := by exact_mod_cast hr.trans_le hm
  have ht : 0 < (r:ℝ) / m := div_pos (by exact_mod_cast hr) hp'
  have hpos : positiveLevels p = {(r:ℝ)/m} := by
    ext t
    rw [mem_singleton]
    constructor
    · intro hh
      obtain ⟨hx,hy⟩ := mem_filter.mp hh
      obtain ⟨⟨b,j⟩,_,rfl⟩ := mem_image.mp hx
      cases b
      · simp [h,U] at hy
      simp [h,U,V]
    intro he
    subst t
    let j : Fin (V true) := ⟨0,hr.trans_le hm⟩
    exact mem_filter.mpr ⟨mem_image.mpr ⟨⟨true,j⟩,mem_univ _,by simp [h,U,V]⟩,ht⟩
  have hv (s) : probe p s = (m:ℝ) * ((r:ℝ) / m) ^ s := by
    unfold probe
    rw [Fintype.sum_sigma,Fintype.sum_bool]
    simp [h,U,V,ht]
  have hs : (levelSet p ((r:ℝ)/m)).card = m := by
    have hh := hv 0
    rw [probe_sum _ hpos.subset (by simpa using ht)] at hh
    simpa using hh
  have hrr := (level_size hp (by norm_num) (by norm_num) ((r:ℝ)/m)).1
  rw [hs,mul_div_cancel₀ _ hp'.ne'] at hrr
  exact ⟨U,V,W,p,hp,by simp [Labels,Fintype.card_sigma,V],
    hpos,hs,by exact_mod_cast hrr,hv⟩

theorem matching_powers {a b L h q : ℕ} (ha : 0 < a) (hb : 0 < b) (hl : 0 < L)
    (hh : h < q) :
    (b:ℝ)^h * L * ((a:ℝ)^(q-h) / ((b:ℝ)^h * L)) ^ ((h:ℝ)/q) =
    (a:ℝ)^h * L * ((b:ℝ)^(q-h) / ((a:ℝ)^h * L)) ^ ((h:ℝ)/q) := by
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hh).ne'
  have h₁ : (a:ℝ)^(q-h) / ((b:ℝ)^h * L) =
      ((a:ℝ) / b)^q * ((b:ℝ)^(q-h) / ((a:ℝ)^h * L)) := by
    rw [div_pow,pow_sub₀ _ (by positivity) hh.le,pow_sub₀ _ (by positivity) hh.le]
    field_simp
  rw [h₁,Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul (by positivity),mul_div_cancel₀ _ hq,Real.rpow_natCast,div_pow]
  field_simp

theorem threshold_pairs {h q : ℕ} (hh : 0 < h) (hq : h < q) :
    ∃ m r n u : ℕ, 0 < r ∧ r ≤ m ∧ 0 < u ∧ u ≤ n ∧
      m < n ∧ n = sizeThreshold h q ∧ (u:ℝ)/n < (r:ℝ)/m ∧
      (m:ℝ) * ((r:ℝ)/m)^((h:ℝ)/q) = (n:ℝ) * ((u:ℝ)/n)^((h:ℝ)/q) := by
  have hp (a b : ℕ) (ha : b < a) (hb : 0 < b) (he :
      a^h * roundUp (a^(q-h)) (b^h) = sizeThreshold h q) :
      ∃ m r n u : ℕ, 0 < r ∧ r ≤ m ∧ 0 < u ∧ u ≤ n ∧
        m < n ∧ n = sizeThreshold h q ∧ (u:ℝ)/n < (r:ℝ)/m ∧
        (m:ℝ) * ((r:ℝ)/m)^((h:ℝ)/q) = (n:ℝ) * ((u:ℝ)/n)^((h:ℝ)/q) := by
    let L := roundUp (a^(q-h)) (b^h)
    have h₁ : 0 < a := hb.trans ha
    have hr : 0 < a^(q-h) := by positivity
    have hu : 0 < b^(q-h) := by positivity
    have hm : a^(q-h) ≤ b^h * L := le_mul_roundUp _ (by positivity)
    have hl : 0 < L := Nat.pos_of_ne_zero fun hz => by simp [hz] at hm; omega
    have hmn : b^h * L < a^h * L := Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_left ha hh.ne') hl
    have hru : b^(q-h) ≤ a^(q-h) := Nat.pow_le_pow_left ha.le _
    refine ⟨b^h*L,a^(q-h),a^h*L,b^(q-h),hr,hm,hu,hru.trans (hm.trans hmn.le),hmn,he,?_,?_⟩
    · exact lt_of_lt_of_le (div_lt_div_of_pos_left (by exact_mod_cast hu)
        (by exact_mod_cast hr.trans_le hm) (by exact_mod_cast hmn))
        (div_le_div_of_nonneg_right (by exact_mod_cast hru) (by positivity))
    push_cast
    exact matching_powers h₁ hb hl hq
  unfold sizeThreshold at *
  rcases le_total (2^q) (3^h * roundUp (3^(q-h)) (2^h)) with hmin|hmin
  · apply hp 2 1 (by decide) (by decide)
    rw [min_eq_left hmin,one_pow,show roundUp (2^(q-h)) 1 = 2^(q-h) by simp [roundUp],
      ← pow_add,Nat.add_sub_of_le hq.le]
  exact hp 3 2 (by decide) (by decide) (min_eq_right hmin).symm

theorem threshold_collision {h q : ℕ} (hh : 0 < h) (hq : h < q) (pad : Bool) :
    ∃ (U V X Y : Bool → ℕ) (Z : Matrix (Labels U) (Labels V) ℚ)
      (W : Matrix (Labels X) (Labels Y) ℚ) (p : Finset (Labels V) → ℝ)
      (s : Finset (Labels Y) → ℝ),
      OptimalMix (Z.map (Rat.castHom ℂ)) (1/2) p ∧
      OptimalMix (W.map (Rat.castHom ℂ)) (1/2) s ∧
      Fintype.card (Labels V) ≤ sizeThreshold h q ∧
      Fintype.card (Labels Y) = sizeThreshold h q ∧
      (pad → Fintype.card (Labels V) = sizeThreshold h q) ∧
      (positiveLevels p).card = 1 ∧ (positiveLevels s).card = 1 ∧
      positiveLevels p ≠ positiveLevels s ∧ probe p ((h:ℝ)/q) = probe s ((h:ℝ)/q) := by
  obtain ⟨m,r,n,u,hr,hm,hu,hn,h₁,h₂,h₃,h₄⟩ := threshold_pairs hh hq
  obtain ⟨U,V,Z,p,hp,hV,hp',_,_,hv⟩ := padded_block r m (if pad then n-m else 0) hr hm
  obtain ⟨X,Y,W,s,hs,hY,hs',_,_,hw⟩ := padded_block u n 0 hu hn
  refine ⟨U,V,X,Y,Z,W,p,s,hp,hs,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hV]; split <;> omega
  · omega
  · intro h
    rw [hV,ite_eq_left h]; omega
  · simp [hp']
  · simp [hs']
  · simpa [hp',hs'] using h₃.ne'
  rw [hv,hw,h₄]

theorem eight_columns : (4:ℝ) * ((4:ℝ)/4)^((1:ℝ)/3) = 4 ∧
    (8:ℝ) * ((1:ℝ)/8)^((1:ℝ)/3) = 4 := by
  have h := matching_powers (a := 2) (b := 1) (L := 4) (h := 1) (q := 3)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at h ⊢

end ATG.A
