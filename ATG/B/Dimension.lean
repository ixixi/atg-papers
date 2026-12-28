module

public import ATG.B.ChainLimit

/-! The clique-cover expansion from set families alone. -/
@[expose] public section
noncomputable section
namespace ATG.B.Chain
open Real Crown Filter Scale Covers Finset
open scoped Topology

variable {n t : ℕ}

theorem extract (hn : 3 ≤ n) (h : Cover true (2*n) t) : t ∈ crowns n := by
  have hh : NeZero n := ⟨by omega⟩
  obtain ⟨f,h⟩ := h
  refine ⟨hh,fun i => f ⟨2*i,by omega⟩,fun j => (f ⟨2*j+1,by omega⟩)ᶜ,?_⟩
  intro i j
  rw [←cross hn,← h (⟨2*i,by omega⟩) (⟨2*j+1,by omega⟩) (by
    intro he; have := congrArg Fin.val he; simp at this; omega),disjoint_left,subset_iff]
  simp

theorem compare (hn : 3 ≤ n) :
    dimension n ≤ cc true (2*n) ∧ cc true (2*n) ≤ dimension n + 2 := by
  obtain ⟨_,S,T,h⟩ := (least_dimension hn).1
  have hx := Covers.even hn h
  have hv : Cover true (2*n) (cc true (2*n)) := @Nat.sInf_mem {t | Cover true (2*n) t} ⟨_,hx⟩
  exact ⟨(least_dimension hn).2 (extract hn hv),Nat.sInf_le hx⟩

theorem compare_all (hn : 6 ≤ n) (c : Bool) :
    dimension (n/2) ≤ cc c n + 2 ∧ cc c n ≤ dimension n + 4 := by
  obtain ⟨_,S,T,h⟩ := (least_dimension (n:=n) (by omega)).1
  obtain ⟨u,hu,hc⟩ := Covers.upper (by omega) h c
  have hc' := Covers.least hc
  have he := Covers.close (Covers.shorten (transpose.mpr hc'.1) (show 2*(n/2)-1 < n by omega))
  rw [show 2*(n/2)-1+1=2*(n/2) by omega] at he
  exact ⟨(least_dimension (by omega)).2 (extract (by omega) he),
    (hc'.2 (transpose.mp hc)).trans hu⟩

theorem dimension_log :
    ∃ C : ℝ, ∀ᶠ n in atTop, |(dimension n:ℝ) * log 2 - (L n + R n / 2)| ≤ C := by
  obtain ⟨C,h⟩ := Sharp.samples_upper Dense.layers
  refine ⟨max C (log 3/2-log π/2),?_⟩
  filter_upwards [h,eventually_ge_atTop 3] with n h hn
  obtain ⟨hne,d,hd,S,T,inc,_⟩ := h
  have hm := least_dimension hn
  have hupper := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hm.2 (show d ∈ crowns n from ⟨hne,S,T,inc⟩)))
    (log_pos (by norm_num : (1:ℝ)<2)).le
  obtain ⟨ht,hc⟩ := levels hn hm.1
  have hlow : L n ≤ (dimension n:ℝ) * log 2 - (log π + log (dimension n/2:ℕ))/2 :=
    (log_le_log (by positivity : (0:ℝ)<n) (Nat.cast_le.mpr hc)).trans (middle (by omega))
  have hx := log_le_log (by positivity : (0:ℝ)<n)
    (show (n:ℝ) ≤ 2^dimension n by exact_mod_cast hc.trans (Nat.choose_le_two_pow _ _))
  rw [log_pow] at hx
  have hy : L n ≤ 3*(↑(dimension n/2:ℕ):ℝ) := by
    have hl : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    apply (hx.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hl)).trans
    exact_mod_cast (show dimension n ≤ 3*(dimension n/2) by omega)
  have hz := log_le_log (show 0 < L n from
    log_pos (by exact_mod_cast (show 1 < n by omega))) hy
  have hp : 0 < dimension n / 2 := by omega
  rw [log_mul (by norm_num) (by positivity)] at hz
  refine abs_le.mpr ⟨?_,?_⟩
  · unfold R
    linarith [le_max_right C (log 3/2-log π/2)]
  · linarith [le_max_left C (log 3/2-log π/2)]

theorem dimension_bits :
    ∃ C : ℝ, ∀ᶠ n in atTop, |(dimension n:ℝ) - (lg n + lg (lg n)/2)| ≤ C := by
  obtain ⟨C,h⟩ := dimension_log
  exact binary_bound h

theorem clique_counts (c : Bool) :
    ∃ C : ℝ, ∀ᶠ n in atTop, |(cc c n:ℝ) - (lg n + lg (lg n)/2)| ≤ C := by
  obtain ⟨C,h⟩ := dimension_log
  have hl : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    apply tendsto_atTop.2
    intro d
    filter_upwards [eventually_ge_atTop (2*d)] with n hn
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
  apply binary_bound (C:=C+4*log 2+log 3)
  filter_upwards [h,hl.eventually h,eventually_ge_atTop 18] with n h1 h2 hn
  have hp := (log_pos (by norm_num : (1:ℝ)<2)).le
  obtain ⟨ha,hb⟩ := compare_all (by omega : 6 ≤ n) c
  have a := mul_le_mul_of_nonneg_right
    (show (dimension (n/2):ℝ) ≤ cc c n + (2:ℝ) by exact_mod_cast ha) hp
  have b := mul_le_mul_of_nonneg_right
    (show (cc c n:ℝ) ≤ dimension n + (4:ℝ) by exact_mod_cast hb) hp
  obtain ⟨x,y⟩ := Covers.half hn
  change |(dimension (n/2):ℝ) * log 2 - (L (n/2) + R (n/2) / 2)| ≤ C at h2
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h2).1], by
    linarith [(abs_le.mp h1).2,log_pos (by norm_num : (1:ℝ)<3)]⟩

theorem dimension_liminf :
    lg (2*π)/2 ≤ liminf (fun n : ℕ => (dimension n:ℝ) - (lg n + lg (lg n)/2)) atTop := by
  have h : ∀ᶠ n in atTop, IsLeast (crowns n) (dimension n) :=
    (eventually_ge_atTop 3).mono (fun _ hn => least_dimension hn)
  have ht : Tendsto (fun n => (dimension n:ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (tendsto_atTop_add_const_right atTop (-1)
      (largeL.atTop_div_const (log_pos (by norm_num : (1:ℝ)<2))))
    filter_upwards [h,eventually_ge_atTop 3] with n hs hn
    change lg n + -1 ≤ _
    linarith only [sample_floor hn hs.1]
  have h0 := (tendsto_atTop_add_const_right atTop (-1) ht).const_div_atTop (2:ℝ)
  have h1 : Tendsto (fun n => 1 + 2 / ((dimension n:ℝ)-1)) atTop (𝓝 1) := by
    simpa only [sub_eq_add_neg,add_zero] using h0.const_add 1
  have he : Tendsto (fun n => lg (2*π)/2 - 3*lg (1+2/((dimension n:ℝ)-1))/2)
      atTop (𝓝 (lg (2*π)/2)) := by
    simpa only [lg,log_one,zero_div,mul_zero,sub_zero] using
      (((((h1.log one_ne_zero).div_const (log 2)).const_mul 3).div_const 2).const_sub (lg (2*π)/2))
  obtain ⟨B,hB⟩ := dimension_bits
  apply he.liminf_eq.ge.trans
  apply liminf_le_liminf _ (isBoundedUnder_of_eventually_ge
    (he.eventually (le_mem_nhds (sub_lt_self _ zero_lt_one))))
    (isBoundedUnder_of_eventually_le (hB.mono fun _ hn => (abs_le.mp hn).2)).isCoboundedUnder_ge
  filter_upwards [h,eventually_ge_atTop 3,ht.eventually (eventually_ge_atTop 2)] with n hs hn hj
  exact overhead hn hs.1

end ATG.B.Chain
