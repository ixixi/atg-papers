module

public import ATG.A.Lower

/-! Singleton quantum weights (x,y,b). The support upper bound
is specialized to labelled lists. ATG.A.CVZ.singleton_existence supplies these properties. -/

@[expose] public section
noncomputable section
namespace ATG.A
open Finset Real

variable {E K : Type} [Fintype E] [DecidableEq E] [Fintype K] {Z : Matrix K E ℂ}
    {B : Finset E} {L : Matrix E K ℂ} {p : Finset E → ℝ} {b x y : ℝ} {f : Evaluation}

def entropyNat {J : Type} [Fintype J] (p : J → ℝ) : ℝ := - ∑ i, p i * log (p i)

def rowSum (P : Matrix E E ℝ) (i : E) : ℝ := ∑ j, P i j

def colSum (P : Matrix E E ℝ) (j : E) : ℝ := ∑ i, P i j

/-- CVZ, Definitions 2.1–2.3 and 3.15–3.16, Theorems 3.19, 3.30
and 3.34 and Corollary 3.31. Entropies are in nats throughout this file. -/
def SingletonData (x y b : ℝ) (f : Evaluation) : Prop :=
  MonotoneLocal f ∧ AdditiveBlocks f ∧ Multiplicative f ∧
  (∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K], f (0 : Triple I J K) = 0) ∧
  (∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [Nonempty I] [Nonempty J] [Nonempty K]
    (X : Triple I J K), Mixed X → f X =
      (Fintype.card I : ℝ)^x * (Fintype.card J : ℝ)^y * (Fintype.card K : ℝ)^b) ∧
  (∀ {E : Type} [Fintype E] [DecidableEq E] (W : Matrix E E ℂ), listTensor W ≠ 0 →
    ∃ P : Matrix E E ℝ, (∀ i j, 0 ≤ P i j) ∧ ∑ i, ∑ j, P i j = 1 ∧
      (∀ i j, 0 < P i j → W i j ≠ 0) ∧ log (f (listTensor W)) ≤
      x * entropyNat (colSum P) + y * entropyNat (colSum P) + b * entropyNat (rowSum P))

def SingletonExistence : Prop :=
  ∀ x y b : ℝ, 0 ≤ x → 0 ≤ y → 0 < b → b < 1 → x+y = 1-b →
    ∃ f : Evaluation, SingletonData x y b f

theorem singleton_weighted (hb' : b < 1) (hxy : x+y = 1-b)
    (hf : SingletonData x y b f) : Weighted b f := by
  obtain ⟨hm,ha,hp,hz,hM,-⟩ := hf
  refine ⟨hm,ha,hp,?_⟩
  intro I _ _
  cases isEmpty_or_nonempty I with
  | inl h =>
    have hw : wire I = 0 := funext fun i => isEmptyElim i
    rw [hw,hz]
    simp [Real.zero_rpow (by linarith : 1-b ≠ 0)]
  | inr h =>
    have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [hM _ (mixed_wire I),Fintype.card_unit,Nat.cast_one,one_rpow,mul_one,
      ← Real.rpow_add hn,hxy]

theorem gibbs_term {v w C : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (hc : 0 < C)
    (hp : 0 < v → 0 < w) :
    v * log w - v * log v ≤ v * log C + w / C - v := by
  rcases hv.eq_or_lt with hz|hv
  · rw [← hz]
    simp [div_nonneg hw hc.le]
  have hw' := hp hv
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show 0 < w / C / v by positivity)) hv.le
  rw [log_div (by positivity) hv.ne',log_div hw'.ne' hc.ne' ,mul_sub v _ 1,
    mul_div_cancel₀ _ hv.ne'] at h
  linarith

omit [DecidableEq E] in
theorem gibbs {v w : E → ℝ} {C : ℝ} (hv : ∀ i, 0 ≤ v i) (hvs : ∑ i,v i = 1)
    (hw : ∀ i, 0 ≤ w i) (hws : ∑ i,w i = C) (hc : 0 < C)
    (hp : ∀ i, 0 < v i → 0 < w i) :
    entropyNat v + ∑ i,v i * log (w i) ≤ log C := by
  have h := sum_le_sum (s := univ) fun i _ => gibbs_term (hv i) (hw i) hc (hp i)
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,← sum_div,← sum_mul,
    hvs,hws,div_self hc.ne'] at h
  unfold entropyNat
  linarith

omit [DecidableEq E] in
theorem support_entropy {P : Matrix E E ℝ} (hP : ∀ i j, 0 ≤ P i j)
    (h₁ : ∑ i, ∑ j, P i j = 1) (hb : 0 < b) (hb' : b < 1)
    {v w : E → ℝ} {C : ℝ} (hv : ∀ i, 0 ≤ v i) (hvs : ∑ i,v i = C)
    (hw : ∀ i, 0 ≤ w i) (hws : ∑ i,w i = C) (hc : 0 < C)
    (hs : ∀ i j, 0 < P i j → 0 < w i ∧ 0 < v j ∧
      0 ≤ (1-b) * log (v j) + b * log (w i)) :
    (1-b) * entropyNat (colSum P) + b * entropyNat (rowSum P) ≤ log C := by
  have hr : ∀ i, 0 ≤ rowSum P i := fun i => sum_nonneg fun j _ => hP i j
  have hl : ∀ j, 0 ≤ colSum P j := fun j => sum_nonneg fun i _ => hP i j
  have hrow := gibbs hr h₁ hw hws hc (by
    intro i hi
    by_contra hn
    exact hi.not_ge (sum_nonpos (fun j _ => le_of_not_gt (fun hh => hn (hs i j hh).1))))
  have hcol := gibbs hl (by unfold colSum; rw [sum_comm,h₁]) hv hvs hc (by
    intro j hj
    by_contra hn
    exact hj.not_ge (sum_nonpos (fun i _ => le_of_not_gt (fun hh => hn (hs i j hh).2.1))))
  have hm : 0 ≤ (1-b) * ∑ j,colSum P j * log (v j) + b * ∑ i,rowSum P i * log (w i) := by
    simp only [colSum,rowSum,sum_mul,mul_sum]
    rw [sum_comm, ← sum_add_distrib]
    apply sum_nonneg
    intro i _
    rw [← sum_add_distrib]
    apply sum_nonneg
    intro j _
    rcases (hP i j).eq_or_lt with hz|hp
    · simp [← hz]
    nlinarith only [mul_nonneg hp.le (hs i j hp).2.2]
  linarith only [hm,mul_le_mul_of_nonneg_left hcol (sub_nonneg.mpr hb'.le),
    mul_le_mul_of_nonneg_left hrow hb.le]

def rowWeight (p : Finset E → ℝ) (B : Finset E) (b : ℝ) (i : E) :=
  if i ∈ B then loadAt p i ^ (b-1) else 0

theorem row_total (hp : OptimalMix Z b p) (hb : 0 < b) (hb' : b < 1)
    (hB : 0 < p B) : ∑ i,rowWeight p B b i = objective b (loadAt p) := by
  unfold rowWeight objective
  rw [Fintype.sum_extend_by_zero,
    ← sum_fiberwise_of_maps_to' (s := B) (t := univ.image (loadAt p))
      (g := loadAt p) (fun i _ => mem_image_of_mem _ (mem_univ i)) (fun t => t ^ (b-1)),
    ← sum_fiberwise_of_maps_to' (s := univ) (t := univ.image (loadAt p))
      (g := loadAt p) (fun i hi => mem_image_of_mem _ hi) (fun t => t ^ b)]
  apply sum_congr rfl
  intro t ht
  have he : B.filter (fun i => loadAt p i = t) = B ∩ levelSet p t := by
    ext; simp [levelSet]
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,he,(level_size hp hb hb' t).2 B hB,
    (level_size hp hb hb' t).1,mul_assoc]
  obtain ⟨i,_,rfl⟩ := mem_image.mp ht
  rcases (load_nonneg hp.1 i).eq_or_lt with hz|ht'
  · rw [← hz,zero_mul,Real.zero_rpow hb.ne']
    rfl
  rw [Real.rpow_sub ht',Real.rpow_one,mul_div_cancel₀ _ ht'.ne']
  rfl

theorem weighted_upper (hb : 0 < b) (hb' : b < 1) (hxy : x+y = 1-b)
    (hf : SingletonData x y b f) (hp : OptimalMix Z b p) :
    f (listTensor Z) ≤ objective b (loadAt p) := by
  obtain ⟨D,hD⟩ := active_basis hp.1
  obtain ⟨M,hM⟩ := (hp.1.2.2 _ hD).1
  rw [← coords_value hf.1 (hp.1.2.2 _ hD) hM]
  let W := coords D M Z
  let v := fun j => loadAt p j ^ b
  let w := rowWeight p D b
  have hv (j) : 0 ≤ v j := Real.rpow_nonneg (load_nonneg hp.1 _) _
  have hw (i) : 0 ≤ w i := ite_nonneg (Real.rpow_nonneg (load_nonneg hp.1 _) _) le_rfl
  by_cases hh : listTensor W = 0
  · rw [hh,weighted_zero hb' (singleton_weighted hb' hxy hf)]
    exact sum_nonneg fun j _ => hv j
  obtain ⟨P,hP,h₁,hs,hf'⟩ := hf.2.2.2.2.2 W hh
  have hz (i j) (hij : 0 < P i j) : 0 < w i ∧ 0 < v j ∧
      0 ≤ (1-b) * log (v j) + b * log (w i) := by
    obtain ⟨hi,hi',hl⟩ := coords_support hp hb hb' hD hM (hs i j hij)
    have hj := hi'.trans_le hl
    simp only [w,rowWeight,hi,↓reduceIte,v,Real.log_rpow hi',Real.log_rpow hj]
    refine ⟨by positivity,by positivity,?_⟩
    nlinarith only [mul_nonneg (mul_nonneg hb.le (sub_nonneg.mpr hb'.le))
      (sub_nonneg.mpr (Real.log_le_log hi' hl))]
  have hc : 0 < objective b (loadAt p) := by
    by_contra hn
    have hx : ∑ i, ∑ j, P i j ≤ 0 := by
      refine sum_nonpos fun i _ => sum_nonpos fun j _ => le_of_not_gt fun h' => hn ?_
      exact (hz i j h').2.1.trans_le (single_le_sum (f := v) (fun j _ => hv j) (mem_univ j))
    linarith
  have h := support_entropy hP h₁ hb hb' hv rfl hw (row_total hp hb hb' hD) hc hz
  have hpos := zero_lt_one.trans_le (weighted_pos (singleton_weighted hb' hxy hf) hh)
  apply (Real.log_le_log_iff hpos hc).mp
  rw [← add_mul,hxy] at hf'
  exact hf'.trans h

end ATG.A
