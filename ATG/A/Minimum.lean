module

public import ATG.A.Density
public import ATG.A.CVZ.Existence

/-! Extremal forms of the minimum theorem for arbitrary complex lists. -/

@[expose] public section
noncomputable section
namespace ATG.A
open Finset

variable {E K K' : Type} [Fintype E] [DecidableEq E] [Fintype K] [Fintype K']
    {Z : Matrix K E ℂ} {b x y : ℝ}

def weightedRange (b : ℝ) (Z : Matrix K E ℂ) : Set ℝ :=
  {r | ∃ f : Evaluation, Weighted b f ∧ f (listTensor Z) = r}

theorem column_minimum
    (hb : 0 < b) (hb' : b < 1) (hxy : x+y = 1-b)
    {Q : Evaluation} (hQ : SingletonData x y b Q) (Z : Matrix K E ℂ) :
    IsLeast (weightedRange b Z) (Q (listTensor Z)) ∧
    IsGreatest (objective b '' basePolytope Z) (Q (listTensor Z)) ∧
    ∀ p, OptimalMix Z b p →
      Q (listTensor Z) = ∑ t ∈ univ.image (loadAt p),
        ((levelSet p t).card : ℝ) ^ (1-b) * (levelRank Z p t : ℝ) ^ b := by
  have hw := singleton_weighted hb' hxy hQ
  have he (p) (hp : OptimalMix Z b p) : Q (listTensor Z) = objective b (loadAt p) :=
    le_antisymm (weighted_upper hb hb' hxy hQ hp) (weighted_lower hb hb' hw hp)
  obtain ⟨p,hp⟩ := optimal_exists Z hb
  refine ⟨⟨⟨Q,hw,rfl⟩,?_⟩,⟨⟨loadAt p,⟨p,hp.1,rfl⟩,(he p hp).symm⟩,?_⟩,
    fun r hr => (he r hr).trans (principal_value hr hb hb')⟩
  · rintro _ ⟨f,hf,rfl⟩
    exact (he p hp).le.trans (weighted_lower hb hb' hf hp)
  · rintro _ ⟨u,hu,rfl⟩
    exact (hp.2 hu).trans (he p hp).ge

/-- The same functional works for every input matrix at a fixed split. -/
theorem tensor_minimum
    (hb : 0 < b) (hb' : b < 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y = 1-b)
    (Z : Matrix K E ℂ) :
    IsLeast (weightedRange b Z) (CVZ.quantum x y b (listTensor Z)) ∧
    IsGreatest (objective b '' basePolytope Z) (CVZ.quantum x y b (listTensor Z)) ∧
    ∀ p, OptimalMix Z b p →
      CVZ.quantum x y b (listTensor Z) = ∑ t ∈ univ.image (loadAt p),
        ((levelSet p t).card : ℝ) ^ (1-b) * (levelRank Z p t : ℝ) ^ b :=
  column_minimum hb hb' hxy (CVZ.singleton_data hx hy hb hb' hxy) Z

theorem minimum_attained
    (hb : 0 < b) (hb' : b < 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y = 1-b)
    (Z : Matrix K E ℂ) :
    ∃ Q : Evaluation, SingletonData x y b Q ∧
      IsLeast (weightedRange b Z) (Q (listTensor Z)) ∧
      IsGreatest (objective b '' basePolytope Z) (Q (listTensor Z)) := by
  obtain ⟨Q,hQ⟩ := CVZ.singleton_existence x y b hx hy hb hb' hxy
  have hh := column_minimum hb hb' hxy hQ Z
  exact ⟨Q,hQ,hh.1,hh.2.1⟩

theorem same_bases
    (hb : 0 < b) (hb' : b < 1) (hxy : x+y = 1-b)
    {Q : Evaluation} (hQ : SingletonData x y b Q) {Y : Matrix K' E ℂ}
    (h : ∀ D, ColumnBasis Z D ↔ ColumnBasis Y D) :
    Q (listTensor Z) = Q (listTensor Y) := by
  have he : basePolytope Z = basePolytope Y := by
    ext u
    simp [basePolytope,Distribution,h]
  have hz := (column_minimum hb hb' hxy hQ Z).2.1
  rw [he] at hz
  exact hz.unique (column_minimum hb hb' hxy hQ Y).2.1

theorem minimum_bits
    {Q : Evaluation} (hQ : SingletonData (1/3) (1/3) (1/3) Q) (hz : listTensor Z ≠ 0) :
    0 < Q (listTensor Z) ∧
    IsLeast {r | ∃ f : Evaluation, LocalRules f ∧ Multiplicative f ∧
      bits (f (listTensor Z)) = r} (bits (Q (listTensor Z))) := by
  have hm := (column_minimum (by norm_num) (by norm_num) (by norm_num) hQ Z).1
  have hw := singleton_weighted (by norm_num) (by norm_num) hQ
  have hp := zero_lt_one.trans_le (weighted_pos hw hz)
  have hh := original_weight.mp hw
  refine ⟨hp,⟨⟨Q,hh.1,hh.2,rfl⟩,?_⟩⟩
  rintro _ ⟨f,hf,hf',rfl⟩
  have he : Q (listTensor Z) ≤ f (listTensor Z) := hm.2 ⟨f,original_weight.mpr ⟨hf,hf'⟩,rfl⟩
  exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) hp he) (by norm_num)

theorem tensor_minimum_bits (hz : listTensor Z ≠ 0) :
    0 < CVZ.quantum (1/3) (1/3) (1/3) (listTensor Z) ∧
    IsLeast {r | ∃ f : Evaluation, LocalRules f ∧ Multiplicative f ∧
      bits (f (listTensor Z)) = r} (bits (CVZ.quantum (1/3) (1/3) (1/3) (listTensor Z))) :=
  minimum_bits (CVZ.singleton_data (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)) hz

def parallelExample : Matrix (Unit ⊕ Unit) (Fin 3 ⊕ Unit) ℂ :=
  Matrix.of fun i j => match i,j with
    | .inl _, .inl _ => 1
    | .inr _, .inr _ => 1
    | _, _ => 0

theorem parallel_value {f : Evaluation} (hf : Weighted b f) :
    f (listTensor parallelExample) = (3:ℝ)^(1-b) + 1 := by
  have he : listTensor parallelExample = blockSum (wire (Fin 3)) (wire Unit) := by
    funext i j k
    rcases i with i|i <;> rcases j with j|j <;> rcases k with k|k <;>
      simp [listTensor,parallelExample,blockSum,wire,delta]
  have hv : f (blockSum (wire (Fin 3)) (wire Unit)) =
    f (wire (Fin 3)) + f (wire Unit) := hf.2.1 _ _
  have h₁ : f (wire (Fin 3)) = (Fintype.card (Fin 3) : ℝ)^(1-b) := hf.2.2.2 _
  have h₂ : f (wire Unit) = (Fintype.card Unit : ℝ)^(1-b) := hf.2.2.2 _
  rw [he,hv,h₁,h₂]
  simp

end ATG.A
