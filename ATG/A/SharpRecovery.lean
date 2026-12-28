module

public import ATG.A.UniversalProbe
public import ATG.A.SizeCollision
public import ATG.A.Threshold

/-! Sharp uniform statements. The real-valued probes refer to the
continuous extension, and on the open interval agree with the tensor
minimum under SingletonExistence. -/

@[expose] public section
noncomputable section
namespace ATG.A
open Finset

def Identifies (B : Finset ℝ) (P : ℕ → ℕ → Prop) : Prop :=
  ∀ {E K E' K' : Type} [Fintype E] [DecidableEq E] [Fintype K]
    [Fintype E'] [DecidableEq E'] [Fintype K'] {Z : Matrix K E ℂ} {Y : Matrix K' E' ℂ}
    {b c : ℝ} {p : Finset E → ℝ} {q : Finset E' → ℝ},
    OptimalMix Z b p → 0 < b → b < 1 → OptimalMix Y c q → 0 < c → c < 1 →
    P (Fintype.card E) (positiveLevels p).card → P (Fintype.card E') (positiveLevels q).card →
    (∀ s ∈ B, probe p s = probe q s) → SameProfile Z p Y q

theorem real_positions {k : ℕ} {B : Finset ℝ} (hB : 2*k ≤ B.card) :
    Identifies B (fun _ l => l ≤ k) := by
  intro E K E' K' _ _ _ _ _ _ Z Y b c p q hp hb hb' hq hc hc' h₁ h₂ he
  exact (arbitrary_recovery hp hb hb' hq hc hc'
    ((any_sample_count h₁ h₂).trans hB)).mp he

theorem rational_positions (k : ℕ) (B : Finset ℚ) (hB : ∀ s ∈ B, 0 ≤ s) :
    Identifies (B.image (fun s : ℚ => (s:ℝ))) (fun _ l => l ≤ k) ↔ 2*k ≤ B.card := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨m,r,n,u,Z,Y,p,q,hp,hq,_,_,h₁,h₂,h₃,h₄,he⟩ := rational_collision B hB hn
    have hh := h hp (by norm_num) (by norm_num) hq (by norm_num) (by norm_num)
      h₁.le h₂.le (by
        intro s hs
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
        exact he x hx)
    exact h₄ (profile_levels hh ▸ h₃)
  intro h
  exact real_positions (by rwa [card_image_of_injective _ Rat.cast_injective])

theorem real_endpoints (k : ℕ) (B E : Finset ℝ) (hB : ∀ s ∈ B, s ∈ Set.Ioo (0:ℝ) 1)
    (hE : E ⊆ {0,1}) (h : 2*k ≤ B.card + E.card) :
    Identifies (B ∪ E) (fun _ l => l ≤ k) := by
  apply real_positions
  rw [card_union_of_disjoint]
  · exact h
  apply disjoint_left.mpr
  intro s hs he
  rcases mem_insert.mp (hE he) with h₀|h₁
  · exact (hB s hs).1.ne' h₀
  exact (hB s hs).2.ne (mem_singleton.mp h₁)

theorem rational_endpoints (k : ℕ) (B E : Finset ℚ) (hB : ∀ s ∈ B, s ∈ Set.Ioo (0:ℚ) 1)
    (hE : E ⊆ {0,1}) :
    Identifies ((B ∪ E).image (fun s : ℚ => (s:ℝ))) (fun _ l => l ≤ k) ↔
      2*k ≤ B.card + E.card := by
  have hd : Disjoint B E := by
    apply disjoint_left.mpr
    intro s hs he
    rcases mem_insert.mp (hE he) with h₀|h₁
    · exact (hB s hs).1.ne' h₀
    exact (hB s hs).2.ne (mem_singleton.mp h₁)
  rw [rational_positions,card_union_of_disjoint hd]
  intro s hs
  rcases mem_union.mp hs with h|h
  · exact (hB s h).1.le
  rcases mem_insert.mp (hE h) with h₀|h₁
  · exact h₀.ge
  rw [mem_singleton.mp h₁]
  exact zero_le_one

theorem sharp_size {h q : ℕ} (hh : 0 < h) (hq : h < q) (hcop : h.Coprime q) (M : ℕ) :
    Identifies {((h:ℝ)/q)} (fun n _ => n ≤ M) ↔ M < sizeThreshold h q := by
  constructor
  · intro h'
    by_contra! hn
    obtain ⟨U,V,X,Y,Z,W,p,s,hp,hs,h₁,h₂,_,_,_,hne,he⟩ := threshold_collision hh hq true
    exact hne (profile_levels (h' hp (by norm_num) (by norm_num) hs (by norm_num) (by norm_num)
      (h₁.trans hn) (h₂.le.trans hn) (by simpa using he)))
  intro hm E K E' K' _ _ _ _ _ _ Z Y b c p s hp hb hb' hs hc hc' h₁ h₂ he
  exact bounded_recovery hq hcop hm hp hb hb' hs hc hc' h₁ h₂ (he _ (mem_singleton_self _))

theorem third_probe (M : ℕ) :
    Identifies {((1:ℝ)/3)} (fun n _ => n ≤ M) ↔ M ≤ 7 := by
  simpa [third_threshold,Nat.lt_succ_iff] using
    sharp_size (h := 1) (q := 3) (by decide) (by decide) (by decide) M

theorem single_position {s : ℝ} (hs : separatesProfiles s) :
    Identifies {s} (fun _ _ => True) := by
  intro E K E' K' _ _ _ _ _ _ Z Y b c p q hp hb hb' hq hc hc' _ _ he
  exact universal_recovery hs hp hb hb' hq hc hc' (he s (mem_singleton_self _))

theorem exact_tensor_samples (hs : SingletonExistence)
    {P : ℕ → ℕ → Prop} {B : Finset ℝ} (hB : ∀ s ∈ B, s ∈ Set.Ioo (0:ℝ) 1)
    (h : Identifies B P)
    {E K E' K' : Type} [Fintype E] [DecidableEq E] [Fintype K]
    [Fintype E'] [DecidableEq E'] [Fintype K'] {Z : Matrix K E ℂ} {Y : Matrix K' E' ℂ}
    {b c : ℝ} {p : Finset E → ℝ} {q : Finset E' → ℝ}
    (hp : OptimalMix Z b p) (hb : 0 < b) (hb' : b < 1)
    (hq : OptimalMix Y c q) (hc : 0 < c) (hc' : c < 1)
    (h₁ : P (Fintype.card E) (positiveLevels p).card)
    (h₂ : P (Fintype.card E') (positiveLevels q).card) :
    (∀ s ∈ B, valueCurve Z (1-s) = valueCurve Y (1-s)) ↔ SameProfile Z p Y q := by
  constructor
  · intro he
    apply h hp hb hb' hq hc hc' h₁ h₂
    intro s hx
    rw [probe_value hs hp hb hb' (hB _ hx).1 (hB _ hx).2,
      probe_value hs hq hc hc' (hB _ hx).1 (hB _ hx).2,he _ hx]
  intro hh s hx
  exact (full_curve hs hp hb hb' hq hc hc').mpr hh _ (sub_pos.mpr (hB _ hx).2)
    (sub_lt_self _ (hB _ hx).1)

theorem uniform_bases {r m : ℕ} {Z : Matrix (Fin r) (Fin m) ℂ}
    (hz : Uniform Z) (hm : r ≤ m) (B : Finset (Fin m)) :
    ColumnBasis Z B ↔ B.card = r := by
  have hu (D : Finset (Fin m)) (L) (hl : Reads Z D L) : D.card ≤ r := by
    simpa using (rank_lower univ hl).trans (Matrix.rank_le_card_height _)
  constructor
  · rintro ⟨⟨L,hL⟩,hb⟩
    obtain ⟨D,_,hd⟩ := exists_superset_card_eq (s := (∅ : Finset (Fin m))) (n := r)
      (by simp) (by simpa using hm)
    obtain ⟨M,hM⟩ := read_uniform hz D hd
    exact le_antisymm (hu B L hL) (hd.ge.trans (hb D M hM))
  exact fun h => ⟨read_uniform hz B h,fun D L hl => (hu D L hl).trans_eq h.symm⟩

theorem uniform_curves {r m : ℕ} {Z Y : Matrix (Fin r) (Fin m) ℂ}
    (hs : SingletonExistence) (hz : Uniform Z) (hy : Uniform Y) (hm : r ≤ m)
    {s : ℝ} (h : 0 < s) (h' : s < 1) : valueCurve Z (1-s) = valueCurve Y (1-s) := by
  obtain ⟨Q,hQ⟩ := hs (1-s) 0 s (sub_nonneg.mpr h'.le) le_rfl h h' (add_zero _)
  rw [valueCurve,valueCurve,sub_sub_cancel,(column_minimum h h' (add_zero _) hQ Z).1.csInf_eq,
    (column_minimum h h' (add_zero _) hQ Y).1.csInf_eq]
  exact same_bases h h' (add_zero _) hQ
    (fun B => (uniform_bases hz hm B).trans (uniform_bases hy hm B).symm)

end ATG.A
