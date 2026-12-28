module

public import ATG.B.Achieve
public import ATG.B.Dense

/-! The entropy threshold for a prescribed density and the least number of samples. -/
@[expose] public section
noncomputable section
namespace ATG.B.Sharp
open Real Filter Atoms Crown Scale

variable {p ε : ℝ}

/-- A single constant works for the whole closed interval of densities. -/
theorem compact (dense : Dense.Layers) (he : 0 < ε) (he' : ε < 1) :
    ∃ C : ℝ, ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ∀ p : ℝ, ε ≤ p → p ≤ 1-ε →
      ∀ n : ℕ, [NeZero n] → 3 ≤ n → L n + log t / 2 + C ≤ t * binEntropy p →
        Scale.weight p t < t ∧ Design n t (Scale.weight p t) (t-Scale.weight p t-1) := by
  obtain ⟨u,hu,D,hd⟩ := dense (ε/2) (by positivity) (by linarith)
  refine ⟨2*high - low + 4 - 2*log ε - log u,max D ⌈2/ε⌉₊,?_⟩
  intro t ht p hp hq n _ hn hs
  have ht' : 2 ≤ (t:ℝ)*ε :=
    (div_le_iff₀ he).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_of_max_le_right ht)))
  have hp' : 0 < p := he.trans_le hp
  have hq' : p < 1 := by linarith
  have hx := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg t : (0:ℝ) ≤ t)
  have hy := mul_le_mul_of_nonneg_left (by linarith : ε ≤ 1-p) (Nat.cast_nonneg t : (0:ℝ) ≤ t)
  let k := Scale.weight p t
  have hk : 1 ≤ k := (Nat.one_le_floor_iff _).mpr (by linarith)
  have hk' : (k:ℝ) ≤ t*p := Nat.floor_le (by linarith)
  have hkt : (t:ℝ)*p < k+1 := Nat.lt_floor_add_one _
  have hl : k < t := by exact_mod_cast (show (k:ℝ) < t by linarith)
  refine ⟨hl,hd t k (le_of_max_le_left ht) (by linarith) (by linarith) n hn ?_⟩
  have hb := binom_ge (a := k) (b := t-k) hp' hq' hk (by omega)
  rw [show (k:ℝ) + (↑(t-k:ℕ):ℝ) = t by exact_mod_cast (show k+(t-k) = t by omega),
    show k+(t-k) = t by omega] at hb
  specialize hb (by linarith) (by linarith) (by linarith) (by
    rw [Nat.cast_sub hl.le]; linarith)
  have hf := Nat.choose_pos hl.le
  have hn' : 0 < n := by omega
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul hu.ne' (by positivity)]
  unfold L at hs
  unfold loss at hb
  linarith only [hs,hb,log_le_log he hp,log_le_log he (by linarith : ε ≤ 1-p)]

/-- Rounding up at fixed density absorbs the square-root loss in a binomial coefficient. -/
theorem fixed (dense : Dense.Layers) (hp : 0 < p) (hq : p < 1) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∃ _hn : NeZero n, ∃ t : ℕ,
      L n + R n / 2 ≤ t * binEntropy p ∧
      t * binEntropy p ≤ L n + R n / 2 + C ∧
      Scale.weight p t < t ∧ Design n t (Scale.weight p t) (t-Scale.weight p t-1) := by
  let ε := min p (1-p)
  obtain ⟨A,T,h⟩ := compact dense (show 0 < ε from lt_min hp (sub_pos.mpr hq))
    ((min_le_left _ _).trans_lt hq)
  let H := binEntropy p
  have hH : 0 < H := binEntropy_pos hp hq
  let M := 2/H+1
  have hM : 0 < M := by unfold M; positivity
  let B := max 0 (A + log M / 2)
  have hB : 0 ≤ B := le_max_left _ _
  refine ⟨B+H,?_⟩
  filter_upwards [eventually_ge_atTop 3,largeR.eventually (eventually_ge_atTop (2*B)),
    largeL.eventually (eventually_ge_atTop 1),largeL.eventually (eventually_ge_atTop (T*H))]
      with n hn hR hL hT
  have hn' : NeZero n := ⟨by omega⟩
  have hx : 0 < L n := by linarith
  let t := ⌈(L n + R n/2 + B)/H⌉₊
  have hlo : L n + R n/2 + B ≤ t*H := (div_le_iff₀ hH).mp (Nat.le_ceil _)
  have hup : (t:ℝ)*H ≤ L n + R n/2 + B + H := by
    have he := Nat.ceil_lt_add_one (show 0 ≤ (L n + R n/2 + B)/H from
      div_nonneg (by linarith) hH.le)
    have hh := mul_lt_mul_of_pos_right he hH
    rw [add_mul,div_mul_cancel₀ _ hH.ne',one_mul] at hh
    exact hh.le
  have ht : T ≤ t := Nat.cast_le (α := ℝ) |>.mp (le_of_mul_le_mul_right (by linarith) hH)
  have ht' : (0:ℝ) < t := pos_of_mul_pos_left (by linarith : (0:ℝ) < t*H) hH.le
  have hr : R n ≤ L n := (log_le_sub_one_of_pos hx).trans (by linarith)
  have hmax : (t:ℝ) ≤ M*L n := by
    apply le_of_mul_le_mul_right _ hH
    rw [show M * L n * H = 2 * L n + L n * H by unfold M; field_simp]
    linarith only [hup,hR,hr,le_mul_of_one_le_left hH.le hL]
  have hg := log_le_log ht' hmax
  rw [log_mul hM.ne' hx.ne'] at hg
  change log t ≤ log M + R n at hg
  refine ⟨hn',t,by change _ ≤ t*H; linarith,by change (t:ℝ)*H ≤ _; linarith,
    h t ht p (min_le_left _ _) (by unfold ε; linarith [min_le_right p (1-p)]) n hn ?_⟩
  change _ ≤ t * H
  linarith only [hg,hlo,show A + log M / 2 ≤ B from le_max_right _ _]

theorem samples_upper (dense : Dense.Layers) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∃ _hn : NeZero n, ∃ d : ℕ,
      (d : ℝ) * log 2 ≤ L n + R n / 2 + C ∧ Design n d (d/2) (d-d/2-1) := by
  obtain ⟨C,h⟩ := fixed dense (by norm_num : (0:ℝ)<2⁻¹) (by norm_num)
  refine ⟨C,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨hne,d,_,hd,_,hs⟩ := hn
  rw [binEntropy_two_inv] at hd
  have he : Scale.weight 2⁻¹ d = d/2 := by
    apply Nat.floor_eq_iff (by positivity : 0 ≤ (d:ℝ)*2⁻¹) |>.mpr
    have hlo : (↑(d/2 : ℕ) : ℝ)*2 ≤ d := by exact_mod_cast (show d/2*2 ≤ d by omega)
    have hup : (d:ℝ) < (↑(d/2 : ℕ) + 1 : ℝ)*2 := by exact_mod_cast (show d < (d/2+1)*2 by omega)
    constructor <;> linarith
  rw [he] at hs
  exact ⟨hne,d,hd,hs⟩

theorem samples (dense : Dense.Layers) (P : Law) :
    ∃ C : ℝ, ∀ᶠ n in atTop, IsLeast (sizes P n) (minimum P n) ∧
      |(minimum P n : ℝ) * log 2 - (L n + R n / 2)| ≤ C := by
  obtain ⟨C,h⟩ := samples_upper dense
  refine ⟨max (corr 2⁻¹) C,?_⟩
  filter_upwards [h,eventually_ge_atTop 9] with n hn hn'
  obtain ⟨hne,t,ht,hd⟩ := hn
  have hv : t ∈ sizes P n := ⟨_,mul_pos (by positivity) (mass_pos _ _ _ _),realize (by omega) hd P⟩
  have hm : IsLeast (sizes P n) (minimum P n) :=
    ⟨Nat.sInf_mem ⟨_,hv⟩,fun _ h => Nat.sInf_le h⟩
  have hj := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hm.2 hv))
    (log_pos (by norm_num : (1:ℝ)<2)).le
  exact ⟨hm,abs_le.mpr ⟨by linarith [sample_lower hn' hm.1,le_max_left (corr 2⁻¹) C],
    by linarith [le_max_right (corr 2⁻¹) C]⟩⟩

end ATG.B.Sharp
