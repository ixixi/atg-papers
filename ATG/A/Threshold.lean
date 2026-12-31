module

public import ATG.A.SmallRatio
public import ATG.A.RadicalTrace
public import ATG.A.ProbeData

/-! Below the threshold, a cancelling group would contain a single
pair at a ratio of (3/2)^q. Its two integer constraints are incompatible. -/

@[expose] public section
noncomputable section
namespace ATG.A
open Finset

theorem cancelling_pair {h q M : ℕ} (hq : h < q) {t u : ℝ} {c d : ℤ}
    (ht : LevelData M t c) (hu : LevelData M u d) (hr : t/u = ((3:ℝ)/2)^q)
    (hz : (c:ℝ) * t ^ ((h:ℝ)/q) + (d:ℝ) * u ^ ((h:ℝ)/q) = 0) :
    3^h * roundUp (3^(q-h)) (2^h) ≤ M := by
  have ht' := ht.1
  have hu' := hu.1
  have hm := Int.natAbs_pos.mpr ht.2.2.1
  have hn := Int.natAbs_pos.mpr hu.2.2.1
  have h₀ : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hq).ne'
  have hc : (d.natAbs:ℝ) / c.natAbs = ((3:ℝ)/2)^h := by
    have h₁ := congrArg abs (eq_neg_of_add_eq_zero_left hz)
    rw [abs_mul,abs_neg,abs_mul,abs_of_pos (Real.rpow_pos_of_pos ht' _),
      abs_of_pos (Real.rpow_pos_of_pos hu' _)] at h₁
    have h₂ : (d.natAbs:ℝ) / c.natAbs = t ^ ((h:ℝ)/q) / u ^ ((h:ℝ)/q) := by
      rw [div_eq_div_iff (by positivity) (by positivity),natAbs_real,natAbs_real,
        mul_comm (t ^ ((h:ℝ)/q))]
      exact h₁.symm
    rw [h₂,← Real.div_rpow ht'.le hu'.le,hr,← Real.rpow_natCast_mul (by norm_num),
      mul_div_cancel₀ _ h₀,Real.rpow_natCast]
  have hmn : d.natAbs * 2^h = 3^h * c.natAbs := by
    rw [div_pow,div_eq_div_iff (by positivity) (by positivity)] at hc
    exact_mod_cast hc
  have hcop : Nat.Coprime 3 2 := by decide
  have hd : 3^h ∣ d.natAbs :=
    (hcop.pow h h).dvd_of_dvd_mul_right (hmn.symm ▸ dvd_mul_right _ _)
  obtain ⟨L,hL⟩ := hd
  have hL' : c.natAbs = 2^h * L := by
    rw [hL,mul_assoc,mul_comm L] at hmn
    exact (Nat.eq_of_mul_eq_mul_left (by positivity) hmn).symm
  obtain ⟨r,hrp,hrm,htr⟩ := level_fraction ht
  obtain ⟨s,hsp,_,hus⟩ := level_fraction hu
  have hru : (r:ℝ)/s = ((3:ℝ)/2)^(q-h) := by
    rw [pow_sub₀ _ (by norm_num) hq.le,← hr,← hc,htr,hus]
    field_simp
  have hrs : r * 2^(q-h) = 3^(q-h) * s := by
    rw [div_pow,div_eq_div_iff (by positivity) (by positivity)] at hru
    exact_mod_cast hru
  have hrd : 3^(q-h) ∣ r :=
    (hcop.pow _ _).dvd_of_dvd_mul_right (hrs.symm ▸ dvd_mul_right _ _)
  refine le_trans ?_ hu.2.2.2.1
  rw [hL]
  exact Nat.mul_le_mul_left _ ((roundUp_le (by positivity)).mpr
    ((Nat.le_of_dvd hrp hrd).trans (hrm.trans_eq hL')))

theorem no_small_group {h q M : ℕ} (hq : h < q) (hcop : h.Coprime q)
    (hm : M < sizeThreshold h q) (S : Finset ℝ) (c : ℝ → ℤ) (hn : S.Nonempty)
    (hd : ∀ t ∈ S, LevelData M t (c t))
    (hr : ∀ t ∈ S, ∀ u ∈ S, ∃ a : ℚ, t ^ ((h:ℝ)/q) / u ^ ((h:ℝ)/q) = (a:ℝ)) :
    ∑ t ∈ S, (c t:ℝ) * t ^ ((h:ℝ)/q) ≠ 0 := by
  intro he
  let u := S.min' hn
  let t := S.max' hn
  have hu : u ∈ S := S.min'_mem hn
  have ht : t ∈ S := S.max'_mem hn
  have h₁ := (lt_min_iff.mp hm).1
  have h₂ := (lt_min_iff.mp hm).2
  have htu : u < t := by
    by_contra! h
    have hs : S = {t} := by
      ext s
      exact ⟨fun hs => mem_singleton.mpr (le_antisymm (S.le_max' s hs)
        (h.trans (S.min'_le s hs))),fun hs => (mem_singleton.mp hs).symm ▸ ht⟩
    rw [hs,sum_singleton] at he
    exact mul_ne_zero (by exact_mod_cast (hd t ht).2.2.1)
      (Real.rpow_pos_of_pos (hd t ht).1 _).ne' he
  have hx := small_ratio (Nat.zero_lt_of_lt hq) hcop h₁ (hd t ht) (hd u hu) htu (hr t ht u hu)
  have hs : S = {t,u} := by
    ext s
    rw [mem_insert,mem_singleton]
    constructor
    · intro hs
      rcases (S.min'_le s hs).eq_or_lt with h|h
      · exact Or.inr h.symm
      have hh := small_ratio (Nat.zero_lt_of_lt hq) hcop h₁ (hd s hs) (hd u hu) h (hr s hs u hu)
      apply Or.inl
      have hu' := congrArg (· * u) (hh.trans hx.symm)
      simpa only [div_mul_cancel₀ _ (hd u hu).1.ne'] using hu'
    rintro (rfl|rfl)
    · exact ht
    exact hu
  rw [hs,sum_pair htu.ne'] at he
  exact h₂.not_ge (cancelling_pair hq (hd t ht) (hd u hu) hx he)

theorem bounded_probe {h q M : ℕ} (hq : h < q) (hcop : h.Coprime q)
    (hm : M < sizeThreshold h q) (S : Finset ℝ) (c : ℝ → ℤ) (hn : S.Nonempty)
    (hd : ∀ t ∈ S, LevelData M t (c t)) :
    ∑ t ∈ S, (c t:ℝ) * t ^ ((h:ℝ)/q) ≠ 0 := by
  intro he
  obtain ⟨t,ht⟩ := hn
  have hq' := Nat.zero_lt_of_lt hq
  have hs (s) (h' : s ∈ S) : 0 < s ^ ((h:ℝ)/q) ∧
      ∃ n : ℚ, (s ^ ((h:ℝ)/q)) ^ q = (n:ℝ) := by
    have hp := (hd s h').1
    obtain ⟨r,_,_,hr⟩ := level_fraction (hd s h')
    exact ⟨Real.rpow_pos_of_pos hp _, ((r:ℚ)/(c s).natAbs)^h, by
      rw [← Real.rpow_mul_natCast hp.le,div_mul_cancel₀ _ (by exact_mod_cast hq'.ne'),
        Real.rpow_natCast]; push_cast; exact congrArg (fun t => t^h) hr⟩
  obtain ⟨T,hT,hS,_,hr,hz⟩ := radical_cancel hq' S (fun s : ℝ => s ^ ((h:ℝ)/q)) c hs he t ht
  exact no_small_group hq hcop hm T c ⟨t,hT⟩ (fun s hs => hd s (hS hs)) hr hz

theorem bounded_recovery {h q M : ℕ} (hq : h < q) (hcop : h.Coprime q)
    (hm : M < sizeThreshold h q)
    {E K E' K' : Type} [Fintype E] [DecidableEq E] [Fintype K]
    [Fintype E'] [DecidableEq E'] [Fintype K'] {Z : Matrix K E ℂ} {Y : Matrix K' E' ℂ}
    {b c : ℝ} {p : Finset E → ℝ} {v : Finset E' → ℝ}
    (hp : OptimalMix Z b p) (hb : 0 < b) (hb' : b < 1)
    (hv : OptimalMix Y c v) (hc : 0 < c) (hc' : c < 1)
    (hM : Fintype.card E ≤ M) (hM' : Fintype.card E' ≤ M)
    (he : probe p ((h:ℝ)/q) = probe v ((h:ℝ)/q)) :
    SameProfile Z p Y v := by
  by_contra hn
  exact bounded_probe hq hcop hm _ _ ((disagreement_iff hp hb hb' hv hc hc').mpr hn)
    (disagreement_data hp hb hb' hv hc hc' hM hM') (by rw [← probe_difference,he,sub_self])

end ATG.A
