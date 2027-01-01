module

public import ATG.A.Planar.Placement
public import OAI.LinearAlgebra.SpectralBooks.Prices
public import OAI.LinearAlgebra.SpectralBooks.DiagonalProduct

@[expose] public section

/-! Independent powers and changes of dimension, including collapsed placements. -/

noncomputable section
open scoped Classical
namespace ATG.A.Network
open OAI.LinearAlgebra.SpectralBooks SiteTensor

variable {I J L E : Type} [MetricSpace E]
    {s : Shape I} {X : I → ℂ} {T : Raw.{0} L ℂ} {z : L → Point}

theorem Presents.power (h : Presents s X T z) (n : ℕ) :
    Presents (.copies n s) (powerArray n X) (T.powerTensor n) z := by
  obtain ⟨e,he,ha⟩ := h
  let f : (Fin n → I) ≃ (∀ i, (T.powerTensor n).Leg i) :=
    ⟨fun x i j => e (x j) i,fun y j => e.symm (fun i => y i j),
     fun x => funext fun j => e.symm_apply_apply (x j),by
      intro y
      funext i j
      exact congrFun (e.apply_symm_apply (fun i => y i j)) i⟩
  refine ⟨f, ?_, ?_⟩
  · intro x
    change (∏ j, T.coeff (e (x j))) = _
    simp [he,powerArray]
  · intro p x y
    rw [Agree]
    exact ⟨fun h i hi => funext fun j => (ha _ _ _).mp (h j) i hi,
      fun h j => (ha _ _ _).mpr fun i hi => congrFun (h i hi) j⟩

variable (P : SpectralPlacementPrices ℂ E) (p : Point ↪ E)

theorem rawVal_pow [Fintype L] [Nontrivial L] (x : L ↪ E)
    (T : Raw.{0} L ℂ) (n : ℕ) : rawVal P (T.powerTensor n) x = rawVal P T x ^ n := by
  obtain ⟨φ,hφ⟩ := rawVal_spectrum P x
  have he : ofRaw (T.powerTensor n) = ofRaw T ^ n := ofRaw_groupedPower n T.coeff
  have hh : φ.val (ofRaw T ^ n) = (φ.val (ofRaw T))^n :=
    map_pow (normalizedSpectrum.toRingHom φ) _ _
  rw [hφ,hφ,he,hh,NNReal.coe_pow]
  have aux (a b : ℝ) (ha : 0 ≤ a) : (a^n)^b = (a^b)^n := by
    rw [← Real.rpow_natCast_mul ha,← Real.rpow_mul_natCast ha,mul_comm]
  exact aux _ _ (φ.val (ofRaw T)).property

theorem ofPrice_pow [Fintype I] (s : Shape I) (n : ℕ) (X : I → ℂ) :
    ofPrice P p (.copies n s) (powerArray n X) = (ofPrice P p s X)^n := by
  let := (coordinates s).slotsFinite
  obtain ⟨S,hn,σ,_,hz,_⟩ := common_support (coordinates s).site (coordinates s).site
  let u : S ↪ E := (Function.Embedding.subtype _).trans p
  have h := (asRaw_presents s X).group σ hz
  rw [ofPrice_eq P p (h.power n),ofPrice_eq P p h]
  exact rawVal_pow P u _ _

theorem rawVal_diagonal [Fintype L] [Nonempty L] (x : L → E) (I : Type) [Fintype I] [Nonempty I] :
    rawVal P (Raw.diagonal L ℂ I) x =
      (Fintype.card I:ℝ) ^ (P.price (Raw.diagonal L ℂ (Fin 2)) x) := by
  have hn : (Raw.diagonal L ℂ I).coeff ≠ 0 := by
    intro h
    have hi := congrFun h (fun _ => Classical.arbitrary I)
    rw [Raw.diagonal_coeff_at (Classical.arbitrary L)] at hi
    change (if _ then (1:ℂ) else 0) = 0 at hi
    simp at hi
  have he : P.price (Raw.diagonal L ℂ I) x =
      P.price (Raw.diagonal L ℂ (Fin 2)) x * Real.logb 2 (Fintype.card I) := by
    rcases P.zero_or_common_group_price x with h|⟨φ,c,_,h⟩
    · exact (h (Raw.diagonal L ℂ I) id).trans
        ((zero_mul _).symm.trans (congrArg (· * _) (h (Raw.diagonal L ℂ (Fin 2)) id).symm))
    · exact (h (Raw.diagonal L ℂ I) id).trans ((rawLogPrice_group_diagonal φ id c).trans
        (congrArg (· * _) (h (Raw.diagonal L ℂ (Fin 2)) id).symm))
  rw [rawVal,ite_eq_right hn,he,mul_comm, Real.rpow_mul (by norm_num)]
  rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]

theorem wire_present (a b : Point) (I : Type) [Fintype I] [DecidableEq I] :
    Presents (Shape.leg a ⊠ₛ Shape.leg b) (wireArray I) (Raw.diagonal (Fin 2) ℂ I) ![a,b] := by
  let e : I × I ≃ (Fin 2 → I) := ⟨fun x => ![x.1,x.2],fun v => (v 0,v 1),
    fun _ => rfl,by intro v; funext i; fin_cases i <;> rfl⟩
  refine ⟨e,?_,?_⟩
  · intro x
    change (Raw.diagonal (Fin 2) ℂ I).coeff (e x) = _
    rw [Raw.diagonal_coeff_at 0]
    apply ite_congr _ (fun _ => rfl) (fun _ => rfl)
    apply propext
    rw [Fin.forall_fin_two]
    change (x.1 = x.1 ∧ x.2 = x.1) ↔ x.1 = x.2
    simp [eq_comm]
  · intro p x y
    rw [Fin.forall_fin_two]
    exact and_congr (imp_congr_left eq_comm) (imp_congr_left eq_comm)

theorem diag_present (a b c : Point) (I : Type) [Fintype I] [DecidableEq I] :
    Presents (Shape.leg a ⊠ₛ Shape.leg b ⊠ₛ Shape.leg c) (diagArray I)
      (Raw.diagonal (Fin 3) ℂ I) ![a,b,c] := by
  let e : I × I × I ≃ (Fin 3 → I) := ⟨fun x => ![x.1,x.2.1,x.2.2],fun v => (v 0,v 1,v 2),
    fun _ => rfl,by intro v; funext i; fin_cases i <;> rfl⟩
  refine ⟨e,?_,?_⟩
  · intro x
    change (Raw.diagonal (Fin 3) ℂ I).coeff (e x) = _
    rw [Raw.diagonal_coeff_at 0]
    apply ite_congr _ (fun _ => rfl) (fun _ => rfl)
    apply propext
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true,true_and]
    exact and_congr eq_comm eq_comm
  · intro p x y
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero, and_true]
    exact and_congr (imp_congr_left eq_comm)
      (and_congr (imp_congr_left eq_comm) (imp_congr_left eq_comm))

def fromPlaces (hd : ∀ a b, dist (p a) (p b) = length a b)
    (ht : ∀ a b c, P.price (Raw.diagonal (Fin 3) ℂ (Fin 2)) ![a,b,c] =
      (dist a b + dist b c + dist c a)/2) : NetworkValue where
  val s X := ofPrice P p s X
  nonneg s X := by unfold ofPrice rawVal; split <;> positivity
  mono _ _ h k := ofPrice_mono P p h k
  product s t X Y := ofPrice_mul P p s t X Y
  power s n X := ofPrice_pow P p s n X
  wire a b I := by
    intro _ _ _
    rw [ofPrice_eq P p (wire_present a b I), rawVal_diagonal, P.wire]
    exact congrArg ((Fintype.card I : ℝ) ^ ·) (hd a b)
  diagonal a b c I := by
    intro _ _ _
    have he : p ∘ ![a,b,c] = ![p a,p b,p c] := by funext i; fin_cases i <;> rfl
    rw [ofPrice_eq P p (diag_present a b c I), rawVal_diagonal,he,ht,dist_comm (p c),hd,hd,hd]
    rfl

end ATG.A.Network
