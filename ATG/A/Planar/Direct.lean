module

public import ATG.A.Planar.Width
public import ATG.A.Planar.Band

@[expose] public section

/-! The two triangle evaluations and the rectangle evaluation are normalized
spectral points on their respective finite sets of distinct sites. -/

noncomputable section
open scoped Classical
namespace ATG.A.Network
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open TrianglePrices (three four)

variable {I J K L M N : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype M] [Fintype N]

abbrev triRaw (X : Triple I J K) : Raw.{0} (Fin 3) ℂ where
  Leg := three (A := fun _ => Type) I J K
  finiteLeg := three (inferInstanceAs (Fintype I)) (inferInstanceAs (Fintype J))
    (inferInstanceAs (Fintype K))
  coeff v := X (v 0) (v 1) (v 2)

abbrev rectRaw (X : Four I) : Raw.{0} (Fin 4) ℂ where
  Leg := fun _ => I
  finiteLeg _ := inferInstance
  coeff v := X (v 0) (v 1) (v 2) (v 3)

theorem presents_tri (s : ℝ) (X : Triple I J K) :
    Presents (triShape s) (unpack X) (triRaw X) (triSites s) := by
  let e : ((I × J) × K) ≃ (∀ i, (triRaw X).Leg i) :=
    ⟨fun x => three x.1.1 x.1.2 x.2,fun v => ((v 0,v 1),v 2),
      fun _ => rfl, by intro v; funext i; fin_cases i <;> rfl⟩
  refine ⟨e,fun _ => rfl,?_⟩
  intro p x y
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true,triShape,Agree,and_assoc]
  exact and_congr (imp_congr_left eq_comm)
    (and_congr (imp_congr_left eq_comm) (imp_congr_left eq_comm))

theorem presents_rect (X : Four I) :
    Presents rectShape (pack X) (rectRaw X) rectSites := by
  let e : Quad I ≃ (Fin 4 → I) :=
    ⟨fun x => ![x.1.1,x.1.2,x.2.1,x.2.2],fun v => ((v 0,v 1),(v 2,v 3)),
      fun _ => rfl,by intro v; funext i; fin_cases i <;> rfl⟩
  refine ⟨e,fun _ => rfl,?_⟩
  intro p x y
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true,rectShape,corners,Agree,and_assoc]
  exact and_congr (imp_congr_left eq_comm) (and_congr (imp_congr_left eq_comm)
    (and_congr (imp_congr_left eq_comm) (imp_congr_left eq_comm)))

theorem add_tri (X : Triple I J K) (Y : Triple L M N) :
    ofRaw (triRaw (blockSum X Y)) = ofRaw (triRaw X) + ofRaw (triRaw Y) := by
  rw [← ofRaw_add]
  apply ofRaw_eq_iff.mpr
  let e : ∀ i, (triRaw (blockSum X Y)).Leg i ≃ ((triRaw X).Leg i ⊕ (triRaw Y).Leg i) :=
    three (Equiv.refl (I ⊕ L)) (Equiv.refl (J ⊕ M)) (Equiv.refl (K ⊕ N))
  apply Raw.reindex_equivalent e
  let : ∀ i, Fintype ((triRaw X).Leg i) := (triRaw X).finiteLeg
  let : ∀ i, Fintype ((triRaw Y).Leg i) := (triRaw Y).finiteLeg
  have hh (v : ∀ i, (triRaw X).Leg i ⊕ (triRaw Y).Leg i) :
      blockSum X Y (v 0) (v 1) (v 2) = sumCoeff (triRaw X).coeff (triRaw Y).coeff v := by
    by_cases hl : ∃ x : ∀ i, (triRaw X).Leg i, (fun i => Sum.inl (x i)) = v
    · obtain ⟨x,rfl⟩ := hl
      rw [sumCoeff_inl]
      rfl
    by_cases hr : ∃ x : ∀ i, (triRaw Y).Leg i, (fun i => Sum.inr (x i)) = v
    · obtain ⟨x,rfl⟩ := hr
      rw [sumCoeff_inr]
      rfl
    push Not at hl hr
    rw [sumCoeff_mixed _ _ _ hl hr]
    cases h₀ : v 0 <;> cases h₁ : v 1 <;> cases h₂ : v 2 <;> try rfl
    · rename_i i j k
      exfalso
      exact hl (three i j k) (by funext r; fin_cases r <;>
        first | exact h₀.symm | exact h₁.symm | exact h₂.symm)
    · rename_i l m n
      exfalso
      exact hr (three l m n) (by funext r; fin_cases r <;>
        first | exact h₀.symm | exact h₁.symm | exact h₂.symm)
  exact fun v => hh (fun i => e i (v i))

theorem add_rect (X : Four I) (Y : Four J) :
    ofRaw (rectRaw (blocks X Y)) = ofRaw (rectRaw X) + ofRaw (rectRaw Y) := by
  rw [← ofRaw_add]
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent (fun _ => Equiv.refl (I ⊕ J))
  intro v
  change blocks X Y (v 0) (v 1) (v 2) (v 3) = sumCoeff (rectRaw X).coeff (rectRaw Y).coeff v
  by_cases hl : ∃ x : Fin 4 → I, (fun i => Sum.inl (x i)) = v
  · obtain ⟨x,rfl⟩ := hl
    rw [sumCoeff_inl]
    rfl
  by_cases hr : ∃ x : Fin 4 → J, (fun i => Sum.inr (x i)) = v
  · obtain ⟨x,rfl⟩ := hr
    rw [sumCoeff_inr]
    rfl
  push Not at hl hr
  rw [sumCoeff_mixed _ _ _ hl hr]
  cases h₀ : v 0 <;> cases h₁ : v 1 <;> cases h₂ : v 2 <;> cases h₃ : v 3 <;> try rfl
  · rename_i i j k l
    exfalso
    exact hl ![i,j,k,l] (by funext r; fin_cases r <;>
      first | exact h₀.symm | exact h₁.symm | exact h₂.symm | exact h₃.symm)
  · rename_i i j k l
    exfalso
    exact hr ![i,j,k,l] (by funext r; fin_cases r <;>
      first | exact h₀.symm | exact h₁.symm | exact h₂.symm | exact h₃.symm)

variable (P : SpectralPlacementPrices ℂ Plane)

theorem normalized_add [Nontrivial I] (z : I → Plane) (hz : Function.Injective z)
    (T U V : Raw.{0} I ℂ) (h : ofRaw V = ofRaw T + ofRaw U)
    (d : ℝ) (hd : P.price (Raw.diagonal I ℂ (Fin 2)) z * d = 1) :
    (rawVal P V z)^d = (rawVal P T z)^d + (rawVal P U z)^d := by
  obtain ⟨φ,hφ⟩ := rawVal_spectrum P ⟨z,hz⟩
  have he (W : Raw.{0} I ℂ) : (rawVal P W z)^d = (φ.val (ofRaw W) : ℝ) := by
    have hu (x a : ℝ) (hx : 0 ≤ x) (ha : a*d = 1) : (x^a)^d = x := by
      rw [← Real.rpow_mul hx,ha,Real.rpow_one]
    exact (congrArg (· ^ d) (hφ W)).trans (hu _ _ (φ.val (ofRaw W)).property hd)
  rw [he,he,he,h,φ.property.2.2.1]
  rfl

theorem triangle_additive {s : ℝ} (hs : s^2 = 3) : AdditiveBlocks (triangle (planeValue P) s) := by
  intro I J K L M N _ _ _ _ _ _ X Y
  simp only [triangle,planeValue,fromPlaces]
  rw [ofPrice_eq P xy (presents_tri s _),ofPrice_eq P xy (presents_tri s _),
    ofPrice_eq P xy (presents_tri s _)]
  exact normalized_add P _ (tri_distinct s) _ _ _ (add_tri X Y) _ (by rw [tri_price P hs]; norm_num)

theorem plane_spectral : Spectral (planeValue P) := by
  have hs : right^2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨triangle_additive P (by simp [left]),triangle_additive P hs,?_⟩
  intro I J _ _ _ _ X Y
  simp only [rect,planeValue,fromPlaces]
  rw [ofPrice_eq P xy (presents_rect _),ofPrice_eq P xy (presents_rect _),
    ofPrice_eq P xy (presents_rect _)]
  exact normalized_add P _ rect_distinct _ _ _ (add_rect X Y) _ (by
    rw [rect_price P,mul_inv_cancel₀ width_bounds.1.ne'])

theorem plane_ordinary : Ordinary (triangle (planeValue P) left) :=
  ⟨planeValue P, plane_spectral P, rfl⟩

end ATG.A.Network
