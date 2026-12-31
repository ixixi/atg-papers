module

public import ATG.Graphs.Refinement

/-! A finite group is covered by a short list of translates of a
nonempty subset. The proof counts bad lists directly. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {G D I : Type} [Group G] [Fintype G] [Fintype D]

theorem few_misses {M L k : ℕ} (hl : 0 < L) (hm : L ≤ M)
    (hk : (M:ℝ) * log M < k * (L:ℝ)) : M * (M-L)^k < M^k := by
  have hM : 0 < (M:ℝ) := by exact_mod_cast hl.trans_le hm
  have hL : 0 < (L:ℝ) := by exact_mod_cast hl
  have hi : ((M-L:ℕ):ℝ) / M ≤ exp (-(L:ℝ)/M) := by
    rw [Nat.cast_sub hm,sub_div,div_self hM.ne']
    rw [neg_div, sub_eq_add_neg,add_comm]
    exact add_one_le_exp _
  have h : (M:ℝ) * (((M-L:ℕ):ℝ) / M)^k < 1 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hi k) hM.le)
    rw [← exp_nsmul,nsmul_eq_mul,← exp_log hM,← exp_add,exp_log hM,exp_lt_one_iff]
    rw [← mul_div_assoc,mul_neg,neg_div,← sub_eq_add_neg,sub_neg]
    exact (lt_div_iff₀ hM).mpr (by linarith)
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at h
  exact_mod_cast h

theorem choose_rounds {M L : ℕ} (hl : 0 < L) (hm : L ≤ M) :
    ∃ k : ℕ, M * (M-L)^k < M^k ∧ (k:ℝ)*L ≤ M * (log M + 1) := by
  have hM : 1 ≤ (M:ℝ) := by exact_mod_cast hl.trans_le hm
  have hL : 0 < (L:ℝ) := by exact_mod_cast hl
  let v := M * log M / (L:ℝ)
  have hv : 0 ≤ v := by unfold v; exact div_nonneg (mul_nonneg (by positivity) (log_nonneg hM)) hL.le
  refine ⟨⌊v⌋₊ + 1,few_misses hl hm ?_,?_⟩
  · rw [← div_lt_iff₀ hL,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one v
  have he : (⌊v⌋₊:ℝ) * L ≤ M * log M := (le_div_iff₀ hL).mp (Nat.floor_le hv)
  have hu : (L:ℝ) ≤ M := by exact_mod_cast hm
  push_cast
  linarith

theorem translate_cover (s : Finset G) (hs : s.Nonempty) :
    ∃ k : ℕ, (k:ℝ)*s.card ≤ Fintype.card G * (log (Fintype.card G) + 1) ∧
      ∃ t : Fin k → G, ∀ g : G, ∃ i, t i * g ∈ s := by
  obtain ⟨k,hk,hk'⟩ := choose_rounds (card_pos.mpr hs) (card_le_univ s)
  refine ⟨k,hk',?_⟩
  by_contra! h
  choose bad fail using h
  let U := Fin k → G
  let B := ↥(sᶜ)
  let encode : U → G × (Fin k → B) :=
    fun t => (bad t,fun i => ⟨t i * bad t,mem_compl.mpr (fail t i)⟩)
  have hi : Function.Injective encode := by
    intro t u he
    have hb : bad t = bad u := congrArg Prod.fst he
    funext i
    have hr : t i * bad t = u i * bad u := congrArg (fun q => (q.2 i).val) he
    rw [hb] at hr
    exact mul_right_cancel hr
  have hu := Fintype.card_le_of_injective encode hi
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe,card_compl] at hu
  exact hk.not_ge hu


theorem group_fraction {x : G → I} (hx : Homogeneous x) (p : D → G) :
    ∃ s : Finset G, volume (x ∘ p) * Fintype.card G ≤ volume x * s.card ∧
      ∀ g ∈ s, ∃ d, x g = x (p d) := by
  let s := univ.filter fun g => ∃ d, x g = x (p d)
  let U := univ.image x
  let W := univ.image (x ∘ p)
  refine ⟨s,?_,fun g hg => (mem_filter.mp hg).2⟩
  have hu (i : U) : ∃ g, x g = i.val := by
    obtain ⟨g,_,hg⟩ := mem_image.mp i.property
    exact ⟨g,hg⟩
  have hw (w : W) : ∃ d, x (p d) = w.val := by
    obtain ⟨d,_,hd⟩ := mem_image.mp w.property
    exact ⟨d,hd⟩
  choose a ha using hu
  choose b hb using hw
  let k := fun g => (⟨x g,mem_image_of_mem _ (mem_univ _)⟩ : U)
  let y := fun (w : W) (g : G) => p (b w) * (a (k g))⁻¹ * g
  have he (w : W) (g : G) : x (y w g) = x (p (b w)) := by
    unfold y
    rw [← hx _ _ _ (ha (k g))]
    simp
  let enc : W × G → U × s := fun z =>
    (k z.2,⟨y z.1 z.2,mem_filter.mpr ⟨mem_univ _,b z.1,he _ _⟩⟩)
  have hi : Function.Injective enc := by
    rintro ⟨w,g⟩ ⟨w',g'⟩ e
    have ht : k g = k g' := congrArg Prod.fst e
    have ht' : y w g = y w' g' := congrArg (fun u => u.2.val) e
    have hh : w = w' := by
      apply Subtype.ext
      rw [← hb,← hb,← he w g,← he w' g',ht']
    subst w'
    unfold y at ht'
    rw [ht] at ht'
    exact Prod.ext rfl (mul_left_cancel ht')
  have hv := Fintype.card_le_of_injective enc hi
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at hv
  exact hv


variable {J : Type} [Fintype I] [Fintype J] [Nonempty D] {f : Evaluation}

theorem fee_translate (hf : LocalRules f) (hm : Multiplicative f)
    {l : G → I} {r : G → J} (hl : Homogeneous l) (hr : Homogeneous r)
    (p : D → G) (s : Finset G) (hs : s.Nonempty)
    (he : ∀ g ∈ s, ∃ d, l g = l (p d) ∧ r g = r (p d)) :
    fee f l r ≤ fee f (l ∘ p) (r ∘ p) +
      3/2 * (log (Fintype.card G) - log s.card + log (log (Fintype.card G) + 1)) := by
  obtain ⟨k,hk,t,ht⟩ := translate_cover s hs
  choose u hu using ht
  have hk' : 0 < k := Nat.zero_lt_of_lt (u 1).isLt
  have hg : (1:ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hs' := card_pos.mpr hs
  have hb := log_le_log (by positivity) hk
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity)
    (by linarith [log_nonneg hg])] at hb
  apply (fee_cover hf hm l r u (fee f (l ∘ p) (r ∘ p)) ?_).trans
  · rw [Fintype.card_fin]
    linarith
  intro g
  let a := fun d => l ((t (u g))⁻¹ * p d)
  let b := fun d => r ((t (u g))⁻¹ * p d)
  have h : fee f a b = fee f (l ∘ p) (r ∘ p) :=
    fee_congr hf.1 (fun _ _ => ⟨fun h' => hl.cancel h',hl _ _ _⟩)
      (fun _ _ => ⟨fun h' => hr.cancel h',hr _ _ _⟩)
  rw [← h]
  apply (part_bound hf.1 _ _ _ _ a b ?_).trans
  · rw [← log_le_iff_le_exp (edges_pos hf hm _ _),fee]
    linarith
  intro z hz
  obtain ⟨d,hl',hr'⟩ := he _ (hu z)
  rw [hz] at hl' hr'
  refine ⟨d,?_,?_⟩
  · simpa [a] using hl (t (u g))⁻¹ _ _ hl'.symm
  simpa [b] using hr (t (u g))⁻¹ _ _ hr'.symm

end ATG.Graphs
