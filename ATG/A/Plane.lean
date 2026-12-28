module

public import ATG.A.Local
public import ATG.A.Code
public import ATG.A.Four

/-! External data from the ordinary planar system, restricted to the configurations
used here. Neither the pairing inequality nor a Walsh value is a field of the data. -/

@[expose] public section
noncomputable section
namespace ATG.A
open scoped Matrix

abbrev Profile := Bool → Bool → Bool → Bool → ℝ

/-- Normalized integral on the interval between extreme projections.
The four calibrations are two unit lengths and two diagonal lengths. -/
def LineMean (M : Profile → ℝ) : Prop :=
  (∀ p q : Profile, M (p + q) = M p + M q) ∧
  (∀ (s : ℝ) (p : Profile), M (s • p) = s * M p) ∧
  (∀ p q : Profile, (∀ a b c d, linePattern a b c d → p a b c d = q a b c d) → M p = M q) ∧
  M (fun a b _ _ => wireCut a b) = 1 ∧ M (fun _ _ c d => wireCut c d) = 1 ∧
  M (fun a _ _ d => wireCut a d) = 2 ∧ M (fun _ b c _ => wireCut b c) = 2

theorem rectangle_geometry :
    (1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 ∧
    Real.sqrt (1 ^ 2 + (Real.sqrt 3) ^ 2) = 2 := by
  rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num
  rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]

theorem projected_pattern (x y t : ℝ) :
    linePattern (sideOf t (-Real.sqrt 3 / 2 * x - y / 2))
      (sideOf t (-Real.sqrt 3 / 2 * x + y / 2))
      (sideOf t (Real.sqrt 3 / 2 * x - y / 2))
      (sideOf t (Real.sqrt 3 / 2 * x + y / 2)) :=
  ⟨_, _, _, _, t, by ring, rfl, rfl, rfl, rfl⟩

def cutProfile {I : Type} [Fintype I] (X : Four I) : Profile :=
  fun a b c d => Real.logb 2 (lineRank X a b c d)

/-- External Gaussian formula for every subgroup of a fourth power. -/
def GaussianLaw (Φ : RectangleValue) : Prop :=
  ∃ M : Profile → ℝ, LineMean M ∧
    ∀ {I : Type} [Fintype I] [DecidableEq I] [AddCommGroup I]
      (C : AddSubgroup (I × I × I × I)),
      Φ (indicator4 C) = (2 : ℝ) ^ (M (cutProfile (indicator4 C)) / width)

theorem code_integral {M : Profile → ℝ} (h : LineMean M) (k : ℕ) :
    M (cutProfile (codeArray k)) = 3 * (k:ℝ) := by
  obtain ⟨ha, hs, he, h₁, h₂, h₃, h₄⟩ := h
  let p : Profile := fun a b _ _ => wireCut a b
  let q : Profile := fun _ _ c d => wireCut c d
  let u : Profile := fun a _ _ d => wireCut a d
  let v : Profile := fun _ b c _ => wireCut b c
  calc
    _ = M (((k:ℝ) / 2) • (p + q + u + v)) :=
        he _ _ (fun a b c d h => line_cost k a b c d h)
    _ = _ := by rw [hs, ha, ha, ha]; unfold p q u v; rw [h₁, h₂, h₃, h₄]; ring

/-- The usual change-of-basis invariance on the last two factors, including
a nonzero rescaling. -/
def BasisLaw (Φ : RectangleValue) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (X Y : Four I)
    (A B : Matrix I I ℂ) (s : ℂ), B * A = 1 → A * B = 1 → s ≠ 0 →
    (∀ i j u v, (∑ a, ∑ b, A u a * A v b * X i j a b) = s * Y i j u v) →
      Φ X = Φ Y

theorem character_price {Φ : RectangleValue} (hb : BasisLaw Φ) (hg : GaussianLaw Φ)
    (k : ℕ) : Φ (fourLeg (walsh ℂ k)) = (2:ℝ) ^ (3 * (k:ℝ) / width) := by
  obtain ⟨M, hm, hcode⟩ := hg
  have hi := walsh_inverse ℂ k
  have he : Φ (fourLeg (walsh ℂ k)) = Φ (codeArray k) := by
    refine hb _ _ _ _ ((2:ℂ) ^ k) hi.1 hi.2 (by simp) ?_
    intro a b c d
    rw [transform_fourLeg]
    simp [codeArray, indicator4, mul_ite]
  have hc : Φ (codeArray k) = (2:ℝ) ^ (M (cutProfile (codeArray k)) / width) :=
    hcode (binaryCode k)
  rw [he, hc, code_integral hm]

abbrev Five (I J L : Type) := I → I → J → J → L → ℂ

abbrev FiveValue := ∀ {I J L : Type} [Fintype I] [Fintype J] [Fintype L], Five I J L → ℝ

def joined {I J L R : Type} (X : Triple I I L) (Y : Triple J J R) : Five I J (L × R) :=
  fun i j u v z => X i j z.1 * Y u v z.2

def centerMap {I J L : Type} [Fintype L] (a : L → ℂ) (X : Five I J L) : Five I J Unit :=
  fun i j u v _ => ∑ z, a z * X i j u v z

def pad {I : Type} (X : Four I) : Five I I Unit :=
  fun i j u v _ => X i j u v

/-- Product after adjoining trivial factors, central monotonicity, and removal
of a trivial central factor. The five points have the same hull as the rectangle. -/
def UnionRules (f g : Evaluation) (Φ : RectangleValue) (Ψ : FiveValue) : Prop :=
  (∀ {I J L R : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype R]
    (X : Triple I I L) (Y : Triple J J R), 0 < f X → 0 < g Y →
    Ψ (joined X Y) = (2:ℝ) ^ (bits (f X) / width) * 2 ^ (bits (g Y) / width)) ∧
  (∀ {I J L : Type} [Fintype I] [Fintype J] [Fintype L] (a : L → ℂ) (X : Five I J L),
    Ψ (centerMap a X) ≤ Ψ X) ∧
  (∀ {I : Type} [Fintype I] [DecidableEq I] (X : Four I), Ψ (pad X) = Φ X)

theorem central_contraction {I L : Type} [DecidableEq I] [Fintype L] [DecidableEq L]
    (U V : Matrix L I ℂ) :
    centerMap (fun z => delta z.1 z.2) (joined (listTensor U) (listTensor V)) =
      pad (fourLeg (Uᵀ * V)) := by
  funext i j u v z
  simp [centerMap, Fintype.sum_prod_type, delta, ite_mul, joined, pad, contract_lists]

theorem pairing {f g : Evaluation} {Φ : RectangleValue} {Ψ : FiveValue}
    (h : UnionRules f g Φ Ψ) : PairingBound f g Φ := by
  classical
  obtain ⟨hprod, hmon, hpad⟩ := h
  intro I L _ _ _ U V hu hv
  have hc := hmon (fun z => delta z.1 z.2) (joined (listTensor U) (listTensor V))
  rw [central_contraction, hpad, hprod _ _ hu hv, ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    ← add_div] at hc
  exact hc

/-- Finite portion of the external data used in the separation theorem. -/
def Planar (f : Evaluation) : Prop :=
  LocalRules f ∧ Multiplicative f ∧
  ∃ (g : Evaluation) (Φ : RectangleValue) (Ψ : FiveValue),
    LocalRules g ∧ FourRules Φ ∧ BasisLaw Φ ∧ GaussianLaw Φ ∧ UnionRules f g Φ Ψ

theorem planar_excess {f : Evaluation} (h : Planar f) {k : ℕ} (hk : 0 < k) :
    3 / 2 * (k:ℝ) + 1 + excess k ≤ bits (f (listTensor (twoBases ℂ k))) := by
  obtain ⟨hf, -, g, Φ, Ψ, hg, hΦ, hb, hcut, hc⟩ := h
  exact twoBases_comparison hk hf.1 hf.2.2 hg.1 hg.2.2 (triple_diagonal hg)
    (rectangle_rules hΦ) (pairing hc) (character_price hb hcut k)

end ATG.A
