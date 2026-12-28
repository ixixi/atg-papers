module

public import ATG.B.Complete
import Mathlib.Tactic.FieldSimp

/-! Uniform additive bounds and the second-order coefficient in base two. -/
@[expose] public section
noncomputable section
namespace ATG.B.Covers

open Crown Scale Real Filter
open scoped Topology

theorem half {N : ℕ} (hN : 18 ≤ N) :
    L N ≤ L (N/2) + log 3 ∧ R N ≤ R (N/2) + log 2 := by
  let m := N/2
  have h : 3 ≤ m := by unfold m; omega
  have hp : (3:ℝ) ≤ m := by exact_mod_cast h
  have he : (N:ℝ) ≤ (m:ℝ)*3 := by
    exact_mod_cast (show N ≤ m*3 by unfold m; omega)
  have h1 := log_le_log (show (0:ℝ) < N by exact_mod_cast (show 0 < N by omega)) he
  rw [log_mul (by linarith) (by norm_num)] at h1
  have h2 : L N ≤ L m * 2 := by unfold L; linarith [log_le_log (by norm_num) hp]
  have h3 : 0 < L N := log_pos (by exact_mod_cast (show 1 < N by omega))
  have h4 : 0 < L m := log_pos (by linarith)
  have h5 := log_le_log h3 h2
  rw [log_mul h4.ne' (by norm_num)] at h5
  exact ⟨h1,h5⟩

theorem log_bounds :
    ∃ C : ℝ, ∀ᶠ N in atTop, ∀ c : Bool, IsLeast {t | Cliques c N t} (cc c N) ∧
      |(cc c N : ℝ) * log 2 - (L N + R N / 2)| ≤ C := by
  obtain ⟨C,h⟩ := Sharp.samples_upper Dense.layers
  refine ⟨max (C+4*log 2) (corr 2⁻¹ + log 3 + 3*log 2),?_⟩
  filter_upwards [h,eventually_ge_atTop 18] with N hN hn
  intro c
  obtain ⟨_,d,hd,S,T,inc,_⟩ := hN
  obtain ⟨u,hu,hc⟩ := upper (by omega) inc c
  have hleast := least hc
  have hu' := hleast.2 ((transpose.mp hc) : Cliques c N u)
  have x := mul_le_mul_of_nonneg_right
    (show (cc c N:ℝ) ≤ d+4 by exact_mod_cast hu'.trans hu)
    (log_pos (by norm_num : (1:ℝ)<2)).le
  have y := sample_lower (show 9 ≤ N/2 by omega)
    (lower (by omega) (transpose.mpr hleast.1) golden)
  push_cast at y
  obtain ⟨h1,h2⟩ := half hn
  refine ⟨hleast,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith [le_max_right (C+4*log 2) (corr 2⁻¹ + log 3 + 3*log 2),
      log_pos (by norm_num : (1:ℝ)<2)]
  · linarith [le_max_left (C+4*log 2) (corr 2⁻¹ + log 3 + 3*log 2)]

def lg (a : ℝ) := log a / log 2

theorem binary_bound {f : ℕ → ℕ} {C : ℝ}
    (h : ∀ᶠ n in atTop, |(f n : ℝ) * log 2 - (L n + R n / 2)| ≤ C) :
    ∃ B : ℝ, ∀ᶠ n in atTop, |(f n : ℝ) - (lg n + lg (lg n) / 2)| ≤ B := by
  have hp := log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨(C + |log (log 2)|) / log 2,?_⟩
  filter_upwards [h,largeL.eventually (eventually_gt_atTop 0)] with n h1 h2
  unfold lg
  unfold L at h2
  rw [log_div h2.ne' hp.ne',le_div_iff₀ hp,←abs_of_pos hp,←abs_mul,abs_of_pos hp]
  have e : ((f n:ℝ) - (log n / log 2 + (log (log n) - log (log 2)) / log 2 / 2)) * log 2 =
      (f n:ℝ)*log 2 - (L n + R n/2) + log (log 2)/2 := by
    unfold R L
    field_simp
    ring
  rw [e]
  apply (abs_add_le _ _).trans
  apply add_le_add h1
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_nonneg (log (log 2))]

theorem coefficient (c : Bool) :
    Tendsto (fun N : ℕ => ((cc c N:ℝ)-lg N) / lg (lg N)) atTop (𝓝 (1/2)) := by
  obtain ⟨C,h⟩ := log_bounds
  obtain ⟨B,hB⟩ := binary_bound (f:=cc c) (C:=C) (h.mono (fun _ hn => (hn c).2))
  have hp := log_pos (by norm_num : (1:ℝ)<2)
  have hlg : Tendsto (fun n : ℕ => lg (lg n)) atTop atTop :=
    (tendsto_log_atTop.comp (largeL.atTop_div_const hp)).atTop_div_const hp
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hB,hlg.eventually (eventually_gt_atTop (B/ε)),
    hlg.eventually (eventually_gt_atTop 0)] with n h1 h2 h3
  rw [Real.dist_eq,div_sub' h3.ne',abs_div,abs_of_pos h3,div_lt_iff₀ h3]
  rw [div_lt_iff₀ hε] at h2
  rw [show (cc c n:ℝ)-lg n-lg (lg n)*(1/2) = (cc c n:ℝ)-(lg n+lg (lg n)/2) by ring]
  exact h1.trans_lt (by linarith)

theorem clique_counts (c : Bool) :
    ∃ B : ℝ, ∀ᶠ n in atTop, |(cc c n:ℝ) - (lg n + lg (lg n) / 2)| ≤ B := by
  obtain ⟨C,h⟩ := log_bounds
  exact binary_bound (C:=C) (h.mono (fun _ hn => (hn c).2))

theorem sample_counts (P : Law) :
    ∃ B : ℝ, ∀ᶠ n in atTop, |(minimum P n:ℝ) - (lg n + lg (lg n) / 2)| ≤ B := by
  obtain ⟨C,h⟩ := Sharp.samples Dense.layers P
  exact binary_bound (C:=C) (h.mono (fun _ hn => hn.2))

end ATG.B.Covers
