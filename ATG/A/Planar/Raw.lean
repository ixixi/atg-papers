module

public import ATG.A.Planar.Family
public import ATG.A.Recovery
public import ATG.A.Planar.Calibrated

@[expose] public section

/-! Statements in the units and notation of the original placements. -/

noncomputable section
namespace ATG.A.Network
open OAI.LinearAlgebra.SpectralBooks

theorem triangle_bits (P : System) {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (X : Triple I J K) (hx : 0 < onTriangle P X) :
    P.price (triRaw X) (xy ∘ triSites left) = bits (onTriangle P X) := by
  have h := unnormalize (planeValue P) left X hx
  change ofPrice P xy (triShape left) (unpack X) = (2 : ℝ) ^ bits (onTriangle P X) at h
  rw [ofPrice_eq P xy (presents_tri left X), rawVal] at h
  split at h
  · exact False.elim ((ne_of_gt (by positivity : 0 < (2:ℝ) ^ bits (onTriangle P X))) h.symm)
  · exact (Real.rpow_right_inj (by norm_num) (by norm_num)).mp h

theorem singleton_excluded (P : System) {x y b : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) (hw : x+y+b=1) :
    @onTriangle P ≠ @CVZ.quantum x y b := by
  intro he
  have ho : Ordinary (CVZ.quantum x y b) := ⟨planeValue P, plane_spectral P, he.symm⟩
  have hl := (ordinary_rules ho).1
  have hh : CVZ.quantum x y b (wire (Fin 2)) = (2:ℝ) ^ (2/3:ℝ) := by
    simpa using hl.2.2 (Fin 2)
  rw [CVZ.quantum_mixed hx hy hb (mixed_wire (Fin 2)), Fintype.card_fin, Fintype.card_unit,
    Nat.cast_one, Nat.cast_ofNat, Real.one_rpow,mul_one,← Real.rpow_add (by norm_num)] at hh
  have hxy := (Real.rpow_right_inj (by norm_num) (by norm_num)).mp hh
  exact quantum_not_ordinary hx hy (by linarith : 0 < b) (by linarith) (by linarith) ho

theorem plane_cut (P : System) {M : Profile → ℝ} (hm : LineMean M) (k : ℕ) :
    P.price (rectRaw (codeArray k)) (xy ∘ rectSites) = M (cutProfile (codeArray k)) := by
  have h := calibrated_code (planeValue P) hm k
  simp only [rect,planeValue,fromPlaces] at h
  rw [ofPrice_eq P xy (presents_rect _),rawVal] at h
  split at h
  · rw [Real.zero_rpow (inv_pos.mpr width_bounds.1).ne'] at h
    exact False.elim ((ne_of_gt (by positivity :
      0 < (2:ℝ) ^ (M (cutProfile (codeArray k)) / width))) h.symm)
  · rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), div_eq_mul_inv] at h
    exact mul_right_cancel₀ (inv_pos.mpr width_bounds.1).ne'
      ((Real.rpow_right_inj (by norm_num) (by norm_num)).mp h)

variable {r m : ℕ}

def planePrices (D : System → Prop) (Z : Matrix (Fin r) (Fin m) ℂ) : Set ℝ :=
  {z | ∃ P, D P ∧ z = P.price (triRaw (columns Z)) (xy ∘ triSites left)}

theorem prices_eq (D : System → Prop) (Z : Matrix (Fin r) (Fin m) ℂ)
    (hp : ∀ P, D P → 0 < onTriangle P (columns Z)) :
    prices (family D) Z = planePrices D Z := by
  ext z
  constructor
  · rintro ⟨f,⟨P,hP,hf⟩,rfl⟩
    change @f = @onTriangle P at hf
    subst f
    exact ⟨P,hP,(triangle_bits P _ (hp P hP)).symm⟩
  · rintro ⟨P,hP,rfl⟩
    exact ⟨onTriangle P,⟨P,hP,rfl⟩,triangle_bits P _ (hp P hP)⟩

def BandAt (a : ℕ) (A V : Matrix (Fin r) (Fin m) ℚ) (D : System → Prop) : Prop :=
  ∀ t : ℂ, t ≠ 0 →
    (∀ P, D P → 0 < onTriangle P (columns (extend ℂ A + t • extend ℂ V))) ∧
    let g := sInf (planePrices D (extend ℂ A + t • extend ℂ V)) -
      sSup (prices LocalRules (extend ℂ A))
    g ∈ Set.Icc (jump (gain a)) ((a:ℝ) / 2) ∧ 0.15 * a - 5.8 < g ∧ (a = 64 → 5 < g)

theorem uniform_pencil (a : ℕ) (ha : 39 ≤ a) :
    ∃ A V : Matrix (Fin (2 ^ (64*a))) (Fin (2 ^ (65*a))) ℚ,
      Uniform A ∧ ClosePencil A V ∧ ∀ D : System → Prop, (∃ P, D P) → BandAt a A V D := by
  obtain ⟨A,V,hA,hV,h⟩ := placement_gap a ha
  refine ⟨A,V,hA,hV,?_⟩
  intro D hD t ht
  obtain ⟨hp,hg⟩ := h t ht D hD
  refine ⟨hp,?_⟩
  rwa [← prices_eq D _ hp]

end ATG.A.Network
