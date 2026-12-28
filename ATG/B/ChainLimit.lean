module

public import ATG.B.ChainBound
public import ATG.B.SecondTerm

/-! The sample overhead has a positive lower limit after both logarithms are removed. -/
@[expose] public section
noncomputable section
namespace ATG.B.Chain
open Real Stirling Crown Filter Scale Covers
open scoped Topology

variable {m t n : ℕ}

theorem even (hm : 0 < m) :
    log ((m+m).choose m) ≤ (↑(m+m:ℕ):ℝ)*log 2 - (log π + log m)/2 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show m+m ≠ 0 by omega)
  have hs : log (stirlingSeq (m+m)) ≤ log (stirlingSeq m) := by
    rw [hj,hk]
    exact log_stirlingSeq'_antitone (show k ≤ j by omega)
  have hp := log_le_log (by positivity) (sqrt_pi_le_stirlingSeq hm.ne')
  rw [log_sqrt pi_pos.le] at hp
  have he (d : ℕ) (hd : 0 < d) := log_stirlingSeq_formula d
  rw [he _ (by omega),he _ hm] at hs
  rw [he _ hm] at hp
  simp only [log_div (by positivity : (↑m:ℝ) ≠ 0) (exp_pos _).ne',log_exp,
    log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : (↑m:ℝ) ≠ 0)] at hp
  rw [Nat.cast_add,←two_mul (m:ℝ),log_div (by positivity) (exp_pos _).ne',
    log_mul (by norm_num) (by positivity),log_mul (by norm_num) (by positivity),
    log_div (by positivity) (exp_pos _).ne',log_exp] at hs
  rw [Atoms.log_choose,Nat.cast_add]
  linarith only [hp,hs]

theorem middle (ht : 2 ≤ t) :
    log (t.choose (t/2)) ≤ t*log 2 - (log π + log (t/2:ℕ))/2 := by
  let m := t/2
  have hm : 0 < m := by unfold m; omega
  change log (t.choose m) ≤ t*log 2 - (log π + log m)/2
  rcases show t = m+m ∨ t = m+m+1 by unfold m; omega with he|he
  · rw [he]
    exact even hm
  have hp := Nat.choose_pos (show m ≤ m+m by omega)
  have h : t.choose m ≤ 2*(m+m).choose m := by
    rw [he,Nat.choose_succ_left _ _ hm,two_mul]
    apply Nat.add_le_add_right
    exact increasing (by omega) (by omega)
  have hl := log_le_log (by exact_mod_cast Nat.choose_pos (show m ≤ t by omega))
    (show (t.choose m:ℝ) ≤ 2*((m+m).choose m:ℝ) by exact_mod_cast h)
  rw [log_mul (by norm_num) (by positivity)] at hl
  have ht' : (t:ℝ) = (↑(m+m:ℕ):ℝ)+1 := by exact_mod_cast he
  rw [ht']
  linarith only [even hm,hl]

def crowns (n : ℕ) : Set ℕ :=
  {t | ∃ _ : NeZero n, ∃ S T : Fin n → Finset (Fin t), Inc S T}

def dimension (n : ℕ) := sInf (crowns n)

theorem least_dimension (hn : 3 ≤ n) : IsLeast (crowns n) (dimension n) := by
  have h : NeZero n := ⟨by omega⟩
  have ex : n ∈ crowns n :=
    ⟨h,fun i => {i},fun j => {j,j+1},fun i j => by simp⟩
  exact ⟨Nat.sInf_mem ⟨_,ex⟩,fun _ hh => Nat.sInf_le hh⟩

theorem dimension_eq (hn : 3 ≤ n) (P : Law) : dimension n = minimum P n := by
  have h : NeZero n := ⟨by omega⟩
  have e : crowns n = sizes P n := by
    ext t
    rw [possible hn]
    exact ⟨fun ⟨_,hh⟩ => hh,fun hh => ⟨h,hh⟩⟩
  exact congrArg sInf e

theorem levels (hn : 3 ≤ n) (hs : t ∈ crowns n) : 3 ≤ t ∧ n ≤ t.choose (t/2) := by
  obtain ⟨_,S,T,h⟩ := hs
  have ha := ends hn h 0
  have hb := strict_inc hn h 0
  have hinj : Function.Injective S := fun _ _ e => left_le hn h e.subset
  have hanti : IsAntichain (· ⊆ ·) (↑(Finset.univ.image S) : Set (Finset (Fin t))) := by
    intro A hA B hB hne hab
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hB
    exact hne (congrArg S (left_le hn h hab))
  refine ⟨by omega,?_⟩
  simpa only [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin]
    using hanti.sperner

theorem sample_floor (hn : 3 ≤ n) (hs : t ∈ crowns n) : lg n ≤ t+1 := by
  have ht := (levels hn hs).2.trans (Nat.choose_le_two_pow _ _)
  have he := log_le_log (by positivity : (0:ℝ)<n)
    (show (n:ℝ) ≤ 2^t by exact_mod_cast ht)
  rw [log_pow] at he
  have hh := (div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr he
  exact hh.trans (by linarith)

theorem overhead (hn : 3 ≤ n) (hs : t ∈ crowns n) :
    lg (2*π)/2 - 3*lg (1+2/((t:ℝ)-1))/2 ≤ (t:ℝ) - (lg n + lg (lg n) / 2) := by
  have ht := (levels hn hs).1
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have ht' : (1:ℝ) < t := by exact_mod_cast (show 1 < t by omega)
  have hx : 0 < lg n := div_pos (log_pos hn') h₂
  have he := log_le_log hx (sample_floor hn hs)
  obtain ⟨_,S,T,h⟩ := hs
  have hk := unrestricted hn h
  have hq : (↑(t-t/2:ℕ):ℝ)*2 ≤ t+1 := by exact_mod_cast (show (t-t/2)*2 ≤ t+1 by omega)
  have hb : (t:ℝ)-1 ≤ 2*(↑(t/2:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]; exact_mod_cast (show t ≤ 2*(t/2)+1 by omega)
  have hh : ((t:ℝ)-1)*n*2 ≤ (t+1)*(t.choose (t/2):ℝ) := by
    have h' : (↑(t-1:ℕ):ℝ)*n ≤ (↑(t-t/2:ℕ):ℝ)*(t.choose (t/2):ℝ) := by exact_mod_cast hk
    rw [Nat.cast_sub (by omega),Nat.cast_one] at h'
    linarith only [h',mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (t.choose (t/2)))]
  have hm : 0 < t/2 := by omega
  have hc := Nat.choose_pos (show t/2 ≤ t by omega)
  have ha := sub_pos.mpr ht'
  have hl := log_le_log (by positivity) hh
  rw [log_mul (by positivity) (by norm_num),log_mul ha.ne' (by positivity),
    log_mul (by positivity) (by positivity)] at hl
  have hj := log_le_log ha hb
  rw [log_mul (by norm_num) (by positivity)] at hj
  rw [show 1+2/((t:ℝ)-1) = (t+1)/((t:ℝ)-1) by field_simp; ring]
  unfold lg
  rw [log_div (by positivity) ha.ne',log_mul (by norm_num) pi_pos.ne']
  apply le_of_mul_le_mul_right _ h₂
  simp only [sub_mul,add_mul,div_mul_eq_mul_div,mul_assoc,div_mul_cancel₀ _ h₂.ne']
  unfold lg at he
  linarith only [he,hl,hj,middle (t:=t) (by omega)]

theorem density {p : ℝ} {k N : ℕ → ℕ}
    (hs : ∀ᶠ t in atTop, ∃ _ : NeZero (N t), 3 ≤ N t ∧
      ∃ S T : Fin (N t) → Finset (Fin t), Inc S T ∧
        (∀ i, (S i).card = k t) ∧ (∀ i, (T i).card = k t+1))
    (hp : Tendsto (fun t => (k t:ℝ)/t) atTop (𝓝 p)) :
    limsup (fun t => (N t:ℝ)/(t.choose (k t):ℝ)) atTop ≤ 1-p := by
  have hu : Tendsto (fun t : ℕ => (1 - (k t:ℝ)/t)/(1-1/(t:ℝ))) atTop (𝓝 (1-p)) := by
    simpa only [Pi.div_def,sub_zero,div_one] using (hp.const_sub 1).div
      (((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop 1).const_sub 1) (by norm_num)
  apply le_trans _ hu.limsup_eq.le
  apply limsup_le_limsup _ (isBoundedUnder_of_eventually_ge (Eventually.of_forall
      (fun t : ℕ => show (0:ℝ) ≤ (N t:ℝ)/(t.choose (k t):ℝ) by positivity))).isCoboundedUnder_le
    (isBoundedUnder_of_eventually_le (hu.eventually (ge_mem_nhds (lt_add_one _))))
  filter_upwards [hs,eventually_ge_atTop 2] with t hw ht
  obtain ⟨_,hn,S,T,h,ha,hb⟩ := hw
  have hk := (ends hn h 0).2
  rw [hb] at hk
  have hh : (↑(t-1:ℕ):ℝ)*N t ≤ (↑(t-k t:ℕ):ℝ)*(t.choose (k t):ℝ) := by
    exact_mod_cast adjacent hn h ha hb
  have ht' : (1:ℝ) < t := by exact_mod_cast (show 1 < t by omega)
  have hc : 0 < t.choose (k t) := Nat.choose_pos (by omega)
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one] at hh
  rw [← div_self (by positivity : (t:ℝ) ≠ 0),← sub_div,← sub_div,
    div_div_div_cancel_right₀ (by positivity),div_le_div_iff₀ (by positivity) (by
      rw [div_self (by positivity : (t:ℝ) ≠ 0)]; linarith)]
  rw [div_self (by positivity : (t:ℝ) ≠ 0)]
  linarith only [hh]

end ATG.B.Chain
