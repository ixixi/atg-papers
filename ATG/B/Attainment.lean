module

public import ATG.B.Scaling
public import ATG.B.SharpOptimum

/-! The supremum is attained, including when sample counts are unrestricted. -/
@[expose] public section
noncomputable section
namespace ATG.B.Peaks
open Crown Real Filter Scale ATG.B.Cycle ATG.Types Finset
open scoped Classical Topology

variable (P : Law) {n t : ℕ} {s c : ℝ}

theorem decay (n : ℕ) (hs : 0 < s) : ∀ᶠ t : ℕ in atTop, ∀ u, Win P n t u → u < s := by
  let q := max P.x (max P.y P.z)
  have hq : 0 < q := P.hx.trans_le (le_max_left _ _)
  have hl : q < 1 := max_lt (px P) (max_lt (py P) (pz P))
  have he : Tendsto (fun t : ℕ => 2*(n:ℝ)*q^t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hl).const_mul (2*(n:ℝ))
  filter_upwards [he.eventually (gt_mem_nhds hs)] with t h
  intro u w
  rcases le_or_gt u 0 with hu|hu
  · exact hu.trans_lt hs
  have : NeZero n := w.choose
  obtain ⟨S,T,hh,hb⟩ := win_upper hu w
  have hx := card_le_card ((hh 0 0).mpr (.inl rfl))
  have hy := card_le_univ (T 0)
  rw [Fintype.card_fin] at hy
  refine (hb 0).trans_lt (lt_of_le_of_lt ?_ h)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let a := #(S 0)
  let b := t-#(T 0)
  have he' : a+b+(t-a-b) = t := by unfold a b; omega
  have hz := P.hz
  have hy' := P.hy
  have hx' := P.hx
  calc
    _ ≤ q^a * q^b * q^(t-a-b) := by
      unfold mass
      dsimp [a,b]
      gcongr
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      exact (le_max_right _ _).trans (le_max_right _ _)
    _ = _ := by rw [←pow_add,←pow_add,he']

theorem attained (allowed : ℕ → Prop) (hs : 0 < s) (ht : allowed t) (hw : Win P n t s) :
    ∃ u, allowed u ∧ Win P n u (sSup {v | ∃ j, allowed j ∧ Win P n j v}) := by
  obtain ⟨d,hd⟩ := eventually_atTop.mp (decay P n hs)
  have h₀ : t < d := lt_of_not_ge (fun he => lt_irrefl s (hd t he s hw))
  have : NeZero n := hw.choose
  let I := (j : Fin d) × (Fin n → Word j.val) × (Fin n → Word j.val)
  let val : I → ℝ := fun j =>
    value Prod.fst Prod.snd (Mixed.target j.2.1 j.2.2) (iid j.1.val P.z P.x P.y)
  let F : Finset I := univ.filter (fun j => allowed j.1.val ∧
    Function.Injective j.2.1 ∧ Function.Injective j.2.2)
  have cover (u : ℕ) (v : ℝ) (hu : u < d) (ha : allowed u) (h : Win P n u v) :
      ∃ j ∈ F, v ≤ val j := by
    obtain ⟨_,A,B,hl,hr,hv⟩ := h
    exact ⟨⟨⟨u,hu⟩,A,B⟩,mem_filter.mpr ⟨mem_univ _,ha,hl,hr⟩,(optimum _ _ _ _).2 hv⟩
  obtain ⟨j,hj,hj'⟩ := cover t s h₀ ht hw
  obtain ⟨k,hk,hmax⟩ := exists_max_image F val ⟨j,hj⟩
  obtain ⟨ha,hl,hr⟩ := (mem_filter.mp hk).2
  have he : Win P n k.1.val (val k) := ⟨inferInstance,k.2.1,k.2.2,hl,hr,(optimum _ _ _ _).1⟩
  refine ⟨k.1.val,ha,?_⟩
  have hsup : IsGreatest {v | ∃ u, allowed u ∧ Win P n u v} (val k) := by
    refine ⟨⟨_,ha,he⟩,?_⟩
    rintro v ⟨u,hu,hv⟩
    rcases lt_or_ge u d with h|h
    · obtain ⟨i,hi,hi'⟩ := cover u v h hu hv
      exact hi'.trans (hmax i hi)
    exact (hd u h v hv).le.trans (hj'.trans (hmax j hj))
  rwa [hsup.csSup_eq]

theorem maximum (hn : 3 ≤ n) : ∃ t, Win P n t (best P n) := by
  have : NeZero n := ⟨by omega⟩
  have h := Tags.design hn (show 1 ≤ 1 by decide) (show 1 < n by omega)
    (Nat.choose_one_right n).ge (Nat.le_pow_clog (by decide : 1 < 2) n)
  simpa only [best,true_and] using attained P (fun _ => True)
    (mul_pos (by positivity) (mass_pos _ _ _ _)) trivial (realize hn h P)

theorem optimal (hn : 3 ≤ n) (hs : 0 < s) (hw : Win P n t s)
    (hopt : ∀ v, Win P n t v → v ≤ s) :
    ∃ a b u v : ℕ, u + v < t ∧ n / 2 ≤ (u + v).choose u ∧
      (a:ℝ)*(log P.x-log P.z) ≤ u*(log P.x-log P.z) ∧
      (b:ℝ)*(log P.y-log P.z) ≤ v*(log P.y-log P.z) ∧
      log s = log 2 + L n + t*log P.z + a*(log P.x-log P.z) + b*(log P.y-log P.z) := by
  obtain ⟨_,A,B,hl,hr,hw⟩ := hw
  have hv : value Prod.fst Prod.snd (Mixed.target A B) (iid t P.z P.x P.y) = s :=
    le_antisymm (hopt _ ⟨inferInstance,A,B,hl,hr,(optimum _ _ _ _).1⟩) ((optimum _ _ _ _).2 hw)
  have hinc : Inc (ones ∘ A) (zeros ∘ B) := by
    obtain ⟨_,a,b,_,_,h⟩ := hw
    apply support_cycle P.hz P.hx P.hy (a := a) (b := b)
    intro i j
    specialize h (A i,B j)
    dsimp only at h
    rw [h, target_apply hl hr]
    split <;> simp_all [hs.ne',show n ≠ 0 by omega]
  obtain ⟨k,hk⟩ := Orders.large hn hinc
  obtain ⟨i,j,hi,hj,he⟩ := exact_scaling hn hl hr hinc P
  have ht := strict_inc hn hinc k
  have hb := card_le_univ (zeros (B k))
  rw [Fintype.card_fin] at hb
  dsimp only [Function.comp_apply] at ht hk
  refine ⟨#(ones (A i)),t-#(zeros (B j)),#(ones (A k)),t-#(zeros (B k)),by omega,hk,?_,?_,?_⟩
  · have hh := log_le_log (left_pos P _) (hi k)
    rwa [leftFactor,leftFactor,log_pow,log_pow,log_div P.hx.ne' P.hz.ne'] at hh
  · have hh := log_le_log (right_pos P _) (hj k)
    rwa [rightFactor,rightFactor,log_pow,log_pow,log_div P.hy.ne' P.hz.ne'] at hh
  rw [hv] at he
  have hz := P.hz
  have hi' := left_pos P (A i)
  have hj' := right_pos P (B j)
  rw [he,log_mul (by positivity) hj'.ne',log_mul (by positivity) hi'.ne',
    log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    leftFactor,rightFactor,log_pow,log_pow,log_pow,log_div P.hx.ne' P.hz.ne',
    log_div P.hy.ne' P.hz.ne']
  rfl

end ATG.B.Peaks
