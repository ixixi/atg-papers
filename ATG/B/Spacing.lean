module

public import ATG.B.Penalty

/-! A downward step in the exact log mass has a uniform minimum size. -/
@[expose] public section
noncomputable section
namespace ATG.B.Peaks
open Real Filter Scale Sharp Crown
open scoped Topology

variable (P : Law) {h c r J : ℝ}

def gap (s : ℕ → ℝ) (h : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, let d := code n (s n) - code (n+1) (s (n+1));
                       0 < d → h ≤ d

theorem spaced (hh : 0 < h) (a : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ z : ℤ, 0 < z*h + a → ε ≤ z*h + a := by
  let m := ⌊-a/h⌋
  have hx : 0 < ((m:ℝ)+1)*h+a := by
    linarith only [(div_lt_iff₀ hh).mp (show -a/h < (m:ℝ)+1 from Int.lt_floor_add_one _)]
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx)] with ε he
  intro z hz
  have hl : m < z := Int.floor_lt.mpr ((div_lt_iff₀ hh).mpr (by linarith only [hz]))
  have hm : (m:ℝ)+1 ≤ z := by exact_mod_cast (show m+1 ≤ z by omega)
  exact (show ε < ((m:ℝ)+1)*h+a from he).le.trans
    (add_le_add_left (mul_le_mul_of_nonneg_right hm hh.le) _)

theorem shifts (hh : 0 < h) (x y U V : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z u v : ℤ, |(u:ℝ)| ≤ U → |(v:ℝ)| ≤ V →
      0 < (z:ℝ)*h + (u*x + v*y) → ε ≤ (z:ℝ)*h + (u*x + v*y) := by
  let I := fun X : ℝ => Set.Icc ⌈-X⌉ ⌊X⌋
  have fin (X) : (I X).Finite := Set.finite_Icc _ _
  have mem (w : ℤ) (X : ℝ) (hw : |(w:ℝ)| ≤ X) : w ∈ I X :=
    ⟨Int.ceil_le.mpr (abs_le.mp hw).1,Int.le_floor.mpr (abs_le.mp hw).2⟩
  have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ u ∈ I U, ∀ v ∈ I V, ∀ z : ℤ,
      0 < (z:ℝ)*h + (u*x + v*y) → ε ≤ (z:ℝ)*h + (u*x + v*y) :=
    (eventually_all_finite (fin U)).mpr fun _ _ =>
      (eventually_all_finite (fin V)).mpr fun _ _ => spaced hh _
  obtain ⟨ε,hε,h'⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).and he).exists
  exact ⟨ε,hε,fun z u v hu hv => h' u (mem _ _ hu) v (mem _ _ hv) z⟩

theorem deltaL : Tendsto (fun n : ℕ => L (n+1)-L n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1+1/(n:ℝ)) atTop (𝓝 1) := by
    simpa using ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop 1).const_add 1
  rw [← log_one]
  apply (h.log one_ne_zero).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [L,L,Nat.cast_add,Nat.cast_one,← log_div (by positivity) (by positivity)]
  congr 1
  field_simp

theorem deltaR : Tendsto (fun n : ℕ => R (n+1)-R n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1+(L (n+1)-L n)/L n) atTop (𝓝 1) := by
    simpa using (deltaL.div_atTop largeL).const_add 1
  rw [← log_one]
  apply (h.log one_ne_zero).congr'
  filter_upwards [largeL.eventually (eventually_gt_atTop 0),
    (largeL.comp (tendsto_add_atTop_nat 1)).eventually (eventually_gt_atTop 0)] with n hn hn'
  rw [R,R,←log_div (show L (n+1) ≠ 0 from hn'.ne') hn.ne']
  congr 1
  field_simp
  ring

theorem commensurable (hs : ∃ q : ℚ, log P.x/log P.y = (q:ℝ)) :
    ∃ h : ℝ, 0 < h ∧ ∃ a b : ℤ, log P.x = a*h ∧ log P.y = b*h := by
  obtain ⟨q,hq⟩ := hs
  have hy := log_neg P.hy (py P)
  have hd : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
  rw [Rat.cast_def,div_eq_div_iff hy.ne hd.ne'] at hq
  refine ⟨-log P.y/q.den,by exact div_pos (neg_pos.mpr hy) hd,-q.num,-(q.den:ℤ),?_,?_⟩
  · push_cast
    field_simp
    linarith
  push_cast
  field_simp

variable {s : ℕ → ℝ}

theorem lattice (hh : 0 < h) (hx : ∃ a : ℤ, log P.x = a*h)
    (hy : ∃ b : ℤ, log P.y = b*h) (hz : ∃ j : ℤ, log P.z = j*h)
    (hc : ∀ᶠ n in atTop, ∃ t, encoded P n t (s n) J) : gap s h := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  obtain ⟨j,hj⟩ := hz
  have hu : ∀ᶠ n in atTop, ∃ z : ℤ, code n (s n) = z*h := by
    filter_upwards [hc] with n hn
    obtain ⟨_,x,y,w,_,_,he⟩ := hn
    refine ⟨x*a+y*b+w*j,?_⟩
    rw [he,ha,hb,hj]
    push_cast
    ring
  filter_upwards [hu,(tendsto_add_atTop_nat 1).eventually hu] with n hn hn'
  obtain ⟨u,he⟩ := hn
  obtain ⟨v,hf⟩ := hn'
  dsimp only
  rw [he,hf,← sub_mul]
  intro hw
  have hd : v < u := by exact_mod_cast sub_pos.mp (pos_of_mul_pos_left hw hh.le)
  have hh' : (1:ℝ) ≤ (u:ℝ)-v := by exact_mod_cast (show (1:ℤ) ≤ u-v by omega)
  exact le_mul_of_one_le_left hh.le hh'

theorem rational_gap (hrat : ∃ q : ℚ, log P.x/log P.y = (q:ℝ))
    (hc : ∀ᶠ n in atTop, ∃ t, encoded P n t (s n) J) : ∃ ε, 0 < ε ∧ gap s ε := by
  obtain ⟨h,hh,a,b,ha,hb⟩ := commensurable P hrat
  obtain ⟨ε,hε,he⟩ := shifts hh (log P.z) 0 (2*J) 0
  refine ⟨ε,hε,?_⟩
  filter_upwards [hc,(tendsto_add_atTop_nat 1).eventually hc] with n hn hn'
  obtain ⟨_,x,y,w,hw,_,hx⟩ := hn
  obtain ⟨_,u,v,z,hz,_,hu⟩ := hn'
  dsimp only
  have hd : |((w-z:ℤ):ℝ)| ≤ 2*J := by
    rw [Int.cast_sub]
    linarith only [abs_sub (w:ℝ) (z:ℝ),hw,hz]
  rw [hx,hu,ha,hb,show _ - _ =
    (((x:ℤ)*a+y*b-u*a-v*b:ℤ):ℝ)*h + (((w-z:ℤ):ℝ)*log P.z+((0:ℤ):ℝ)*0) by
      push_cast; ring]
  exact he _ _ _ hd (by simp)

theorem binding_gap (hc : 1/log 2 < c) (hr : tight P c r)
    (ht : binEntropy (Scale.tilt P (rho P)) < 1/c) :
    ∃ ε, 0 < ε ∧ gap (capped P c) ε := by
  obtain ⟨J,M,h⟩ := capped_codes P hc hr
  have hc' := (one_div_pos.mpr (log_pos (by norm_num : (1:ℝ)<2))).trans hc
  have hne : Scale.tilt P r ≠ Scale.tilt P (rho P) :=
    fun e => ht.not_ge (e ▸ hr.2.2.1.2.2)
  have hz : 0 < log (Z P r) := log_pos (lt_of_le_of_ne hr.2.1 fun e =>
    hne (congrArg _ ((Zanti P).injective (e.symm.trans (root P).2.2.symm))))
  have hx : log P.x - log P.y ≠ 0 := by
    intro he
    have e := sub_eq_zero.mp he
    have half (q : ℝ) : Scale.tilt P q = 2⁻¹ := by
      have hu := (log_tilt P q).1
      rw [e,←(log_tilt P q).2] at hu
      have he' := log_injOn_pos (tilt_pos P q) (sub_pos.mpr (tilt_lt P q)) hu
      linarith
    exact hne ((half _).trans (half _).symm)
  obtain ⟨ε,hε,he⟩ := shifts (abs_pos.mpr hx) (log P.y) (log P.z-log P.y) (M/log (Z P r)+1) (2*J)
  refine ⟨ε,hε,?_⟩
  have he' : Tendsto (fun n : ℕ => c*(L (n+1)-L n)) atTop (𝓝 0) := by
    simpa using deltaL.const_mul c
  filter_upwards [h,(tendsto_add_atTop_nat 1).eventually h,he'.eventually
    (lt_mem_nhds (show (-1:ℝ)<0 by norm_num)),he'.eventually (gt_mem_nhds zero_lt_one)]
    with n hn hn' hl hu
  obtain ⟨t,ht,ht',a,b,w,hw,hw',ha⟩ := hn
  obtain ⟨u,hu',hu'',p,q,z,hz',hz'',hp⟩ := hn'
  have ht₁ : |(((t:ℤ)-u:ℤ):ℝ)| ≤ M/log (Z P r)+1 := by
    push_cast
    have hv := (le_div_iff₀ hz).mpr ht'
    have hv' := (le_div_iff₀ hz).mpr hu''
    apply abs_le.mpr
    constructor <;> linarith only [hl,hu,ht,hu',hv,hv']
  have ht₂ : |((w-z:ℤ):ℝ)| ≤ 2*J := by
    rw [Int.cast_sub]
    linarith only [abs_sub (w:ℝ) (z:ℝ),hw,hz']
  dsimp only
  obtain ⟨m,hm⟩ : ∃ m : ℤ, ((a:ℝ)-p)*(log P.x-log P.y) = m*|log P.x-log P.y| := by
    rcases le_total 0 (log P.x-log P.y) with h₁|h₁
    · exact ⟨(a:ℤ)-p,by rw [Int.cast_sub,abs_of_nonneg h₁]; push_cast; rfl⟩
    exact ⟨-((a:ℤ)-p),by rw [abs_of_nonpos h₁]; push_cast; ring⟩
  have heq : code n (capped P c n) - code (n+1) (capped P c (n+1)) =
      (m:ℝ)*|log P.x-log P.y| + ((((t:ℤ)-u:ℤ):ℝ)*log P.y +
        ((w-z:ℤ):ℝ)*(log P.z-log P.y)) := by
    rw [ha,hp,←hm]
    push_cast
    rw [hw',hz'']
    ring
  rw [heq]
  exact he m _ _ ht₁ ht₂

end ATG.B.Peaks
