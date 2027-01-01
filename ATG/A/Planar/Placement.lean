module

public import ATG.A.Planar.Realize
public import OAI.LinearAlgebra.SpectralBooks.SiteTensor.Nonzero
public import OAI.LinearAlgebra.SpectralBooks.SiteTensor.Diagonal
public import OAI.LinearAlgebra.SpectralBooks.SpectralDiagonal

@[expose] public section

/-! All finite presentations of the same array have the same value. -/

noncomputable section
open scoped Classical
namespace ATG.A.Network
open OAI.LinearAlgebra.SpectralBooks SiteTensor

variable {I J L M E : Type} [MetricSpace E]
    {s : Shape I} {t : Shape J} {X : I → ℂ} {Y : J → ℂ}
    {T : Raw.{0} L ℂ} {U : Raw.{0} M ℂ} {z : L → Point} {w : M → Point}

def rawVal (P : SpectralPlacementPrices ℂ E) [Fintype L] (T : Raw.{0} L ℂ) (z : L → E) :=
  if T.coeff = 0 then 0 else (2:ℝ) ^ P.price T z

theorem rawVal_group (P : SpectralPlacementPrices ℂ E) [Fintype L] [Fintype M]
    (T : Raw.{0} L ℂ) (σ : L → M) (z : M → E) :
    rawVal P T (z ∘ σ) = rawVal P (T.group σ) z := by
  unfold rawVal
  rw [P.group]
  have he := not_iff_not.mp (T.group_ne_zero_iff σ)
  simp only [he]

abbrev PointSpectrum (L : Type) [Fintype L] [Nonempty L] :=
  normalizedSpectrum (fun a b : TensorClass.{0} L ℂ => a ≤ b)

theorem rawVal_spectrum (P : SpectralPlacementPrices ℂ E) [Fintype L] [Nontrivial L]
    (x : L ↪ E) : ∃ φ : PointSpectrum L, ∀ T : Raw.{0} L ℂ,
      rawVal P T x = (φ.val (ofRaw T) : ℝ) ^ (P.price (Raw.diagonal L ℂ (Fin 2)) x) := by
  obtain ⟨φ,hφ⟩ := P.normalized x
  refine ⟨φ, fun T => ?_⟩
  have hd := P.diagonal_pos x
  by_cases hT : T.coeff = 0
  · simp [rawVal,hT,(ofRaw_eq_zero_iff T).mpr hT,φ.property.1, Real.zero_rpow hd.ne']
  have hu := φ.property.2.2.2.2 _ _ (one_le_of_ne_zero (mt (ofRaw_eq_zero_iff T).mp hT))
  rw [φ.property.2.1] at hu
  have hu' : 0 < (φ.val (ofRaw T) : ℝ) := by exact_mod_cast zero_lt_one.trans_le hu
  rw [rawVal,ite_eq_right hT,hφ T hT,mul_comm, Real.rpow_mul (by norm_num)]
  rw [Real.rpow_logb (by norm_num) (by norm_num) hu']

theorem rawVal_mul (P : SpectralPlacementPrices ℂ E) [Fintype L] [Nontrivial L]
    (x : L ↪ E) (T U : Raw.{0} L ℂ) :
    rawVal P (T.mul U) x = rawVal P T x * rawVal P U x := by
  obtain ⟨φ,hφ⟩ := rawVal_spectrum P x
  rw [hφ,hφ,hφ,ofRaw_mul,φ.property.2.2.2.1,NNReal.coe_mul]
  exact Real.mul_rpow (φ.val (ofRaw T)).property (φ.val (ofRaw U)).property

theorem rawVal_mono (P : SpectralPlacementPrices ℂ E) [Fintype L] [Nontrivial L]
    (x : L ↪ E) {T U : Raw.{0} L ℂ} (h : U.Restricts T) :
    rawVal P U x ≤ rawVal P T x := by
  obtain ⟨φ,hφ⟩ := rawVal_spectrum P x
  rw [hφ,hφ]
  exact Real.rpow_le_rpow (φ.val _).property (φ.property.2.2.2.2 _ _ (ofRaw_le_iff.mpr h))
    (P.diagonal_pos x).le

theorem common_support [Fintype L] [Fintype M] (z : L → Point) (w : M → Point) :
    ∃ S : Finset Point, Nontrivial S ∧ ∃ (σ : L → S) (τ : M → S),
      Subtype.val ∘ σ = z ∧ Subtype.val ∘ τ = w := by
  let S := insert ((0,0) : Point) (insert (0,1) (Finset.univ.image z ∪ Finset.univ.image w))
  have hn : Nontrivial S :=
    ⟨⟨⟨(0,0),by simp [S]⟩,⟨(0,1),by simp [S]⟩,by simp⟩⟩
  refine ⟨S,hn,fun i => ⟨z i,?_⟩,fun j => ⟨w j,?_⟩,rfl,rfl⟩
  · simp [S]
  · simp [S]

variable (P : SpectralPlacementPrices ℂ E) (p : Point ↪ E)

theorem presents_mono [Fintype I] [Fintype L] [Fintype M]
    (h : Presents s X T z) (k : Presents t Y U w) {K : J → I → ℂ}
    (hk : Local s t K) (hs : ∀ y, Y y = ∑ x, K y x * X x) :
    rawVal P U (p ∘ w) ≤ rawVal P T (p ∘ z) := by
  obtain ⟨S,hn,σ,τ,hz,hw⟩ := common_support z w
  let u : S ↪ E := (Function.Embedding.subtype _).trans p
  have h₁ : p ∘ z = u ∘ σ := by rw [← hz]; rfl
  have h₂ : p ∘ w = u ∘ τ := by rw [← hw]; rfl
  rw [h₁,h₂,rawVal_group,rawVal_group]
  exact rawVal_mono P u (grouped_restriction Subtype.val_injective
    (h.group σ hz) (k.group τ hw) hk hs)

def ofPrice (P : SpectralPlacementPrices ℂ E) (p : Point ↪ E)
    (s : Shape I) (X : I → ℂ) : ℝ :=
  letI := (coordinates s).slotsFinite
  rawVal P (asRaw s X) (p ∘ (coordinates s).site)

theorem ofPrice_mono [Fintype I] {K : J → I → ℂ} (hk : Local s t K)
    (hs : ∀ y, Y y = ∑ x, K y x * X x) : ofPrice P p t Y ≤ ofPrice P p s X := by
  let := (coordinates s).slotsFinite
  let := (coordinates t).slotsFinite
  exact presents_mono P p (asRaw_presents s X) (asRaw_presents t Y) hk hs

theorem ofPrice_eq [Fintype I] [Fintype L] (h : Presents s X T z) :
    ofPrice P p s X = rawVal P T (p ∘ z) := by
  let := (coordinates s).slotsFinite
  exact le_antisymm
    (presents_mono P p h (asRaw_presents _ _) (local_delta s) (fun _ => by simp [delta,ite_mul]))
    (presents_mono P p (asRaw_presents _ _) h (local_delta s) (fun _ => by simp [delta,ite_mul]))

theorem ofPrice_mul [Fintype I] [Fintype J] (s : Shape I) (t : Shape J) (X : I → ℂ) (Y : J → ℂ) :
    ofPrice P p (s ⊠ₛ t) (pairArray X Y) = ofPrice P p s X * ofPrice P p t Y := by
  let := (coordinates s).slotsFinite
  let := (coordinates t).slotsFinite
  obtain ⟨S,hn,σ,τ,hz,hw⟩ := common_support (coordinates s).site (coordinates t).site
  let u : S ↪ E := (Function.Embedding.subtype _).trans p
  have h := (asRaw_presents s X).group σ hz
  have k := (asRaw_presents t Y).group τ hw
  rw [ofPrice_eq P p (h.product k),ofPrice_eq P p h,ofPrice_eq P p k]
  exact rawVal_mul P u _ _

end ATG.A.Network
