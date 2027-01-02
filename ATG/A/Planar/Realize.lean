module

public import ATG.A.Planar.Coordinates
public import OAI.LinearAlgebra.SpectralBooks.SpectralSpace

@[expose] public section

/-! Identifying our local kernels with restrictions of grouped tensors. -/

noncomputable section
open scoped Classical
namespace ATG.A.Network
open OAI.LinearAlgebra.SpectralBooks SiteTensor

variable {I J L M : Type} {s : Shape I} {t : Shape J}
    {X : I → ℂ} {Y : J → ℂ} {T : Raw.{0} L ℂ} {U : Raw.{0} M ℂ}
    {z : L → Point} {w : M → Point}

def Presents (s : Shape I) (X : I → ℂ) (T : Raw.{0} L ℂ) (z : L → Point) : Prop :=
  ∃ e : I ≃ (∀ i, T.Leg i), (∀ x, T.coeff (e x) = X x) ∧
    ∀ p x y, Agree p s x y ↔ ∀ i, z i = p → e x i = e y i

def asRaw (s : Shape I) (X : I → ℂ) : Raw.{0} (coordinates s).Slots ℂ :=
  ⟨(coordinates s).Leg, (coordinates s).legFinite, X ∘ (coordinates s).code.symm⟩

theorem asRaw_presents (s : Shape I) (X : I → ℂ) :
    Presents s X (asRaw s X) (coordinates s).site :=
  ⟨(coordinates s).code,fun x => congrArg X ((coordinates s).code.symm_apply_apply x),
    (coordinates s).agree⟩

def groupCode [Fintype L] (T : Raw.{0} L ℂ) (σ : L → M) :
    (∀ i, T.Leg i) ≃ (∀ j, (T.group σ).Leg j) where
  toFun x _ i := x i.val
  invFun y i := y (σ i) ⟨i,rfl⟩
  left_inv _ := rfl
  right_inv y := by
    funext j i
    obtain ⟨l,rfl⟩ := i
    rfl

theorem Presents.group [Fintype L] (h : Presents s X T z) (σ : L → M) (hz : w ∘ σ = z) :
    Presents s X (T.group σ) w := by
  subst z
  obtain ⟨e,he,ha⟩ := h
  refine ⟨e.trans (groupCode T σ),he,fun p x y => (ha p x y).trans ?_⟩
  constructor
  · intro hh j hj
    funext i
    obtain ⟨l,rfl⟩ := i
    exact hh l hj
  · exact fun hh i hi => congrFun (hh (σ i) hi) ⟨i,rfl⟩

theorem Presents.product {U : Raw.{0} L ℂ} (h : Presents s X T z) (k : Presents t Y U z) :
    Presents (s ⊠ₛ t) (pairArray X Y) (T.mul U) z := by
  obtain ⟨e,he,ha⟩ := h
  obtain ⟨f,hf,hb⟩ := k
  let d : (I × J) ≃ (∀ i, (T.mul U).Leg i) :=
    ⟨fun x i => (e x.1 i, f x.2 i),
     fun y => (e.symm (fun i => (y i).1), f.symm (fun i => (y i).2)),
     fun x => Prod.ext (e.symm_apply_apply x.1) (f.symm_apply_apply x.2), by
      intro y
      funext i
      exact Prod.ext (congrFun (e.apply_symm_apply (fun j => (y j).1)) i)
        (congrFun (f.apply_symm_apply (fun j => (y j).2)) i)⟩
  refine ⟨d,fun x => congrArg₂ (· * ·) (he x.1) (hf x.2), ?_⟩
  intro p x y
  rw [Agree,ha,hb]
  exact ⟨fun h i hi => Prod.ext (h.1 i hi) (h.2 i hi),fun h =>
    ⟨fun i hi => congrArg Prod.fst (h i hi),fun i hi => congrArg Prod.snd (h i hi)⟩⟩

theorem descends {A B : Type} (a : J → A) (b : I → B) (K : J → I → ℂ)
    (h : ∀ y y' x x', a y = a y' → b x = b x' → K y x = K y' x') :
    ∃ κ : A → B → ℂ, ∀ y x, κ (a y) (b x) = K y x := by
  let D (u : A) (v : B) (r : ℂ) := ∃ y x, a y = u ∧ b x = v ∧ K y x = r
  refine ⟨fun u v => if e : ∃ r, D u v r then e.choose else 0, ?_⟩
  intro y x
  have hex : ∃ r, D (a y) (b x) r := ⟨_, y, x, rfl, rfl, rfl⟩
  simp only [dite_eq_left hex]
  obtain ⟨y',x',ha,hb,he⟩ := hex.choose_spec
  exact he.symm.trans (h y' y x' x ha hb)

theorem site_factor [Fintype L] [Nonempty L] {U : Raw.{0} L ℂ}
    (hz : Function.Injective z) (e : I ≃ (∀ i, T.Leg i)) (f : J ≃ (∀ i, U.Leg i))
    (ha : ∀ p x y, Agree p s x y ↔ ∀ i, z i = p → e x i = e y i)
    (hb : ∀ p x y, Agree p t x y ↔ ∀ i, z i = p → f x i = f y i)
    {K : J → I → ℂ} (hk : Local s t K) :
    ∃ κ : ∀ i, U.Leg i → T.Leg i → ℂ, ∀ y x, (∏ i, κ i (f y i) (e x i)) = K y x := by
  induction hk with
  | mul _ _ h₁ h₂ =>
    obtain ⟨a,ha⟩ := h₁
    obtain ⟨b,hb⟩ := h₂
    exact ⟨fun i y x => a i y x * b i y x, fun y x => by rw [Finset.prod_mul_distrib,ha,hb]⟩
  | single p K h =>
    obtain ⟨i,hi⟩ : ∃ i, ∀ j, z j = p → j = i := by
      by_cases h₀ : ∃ j, z j = p
      · obtain ⟨i, rfl⟩ := h₀
        exact ⟨i, fun _ h => hz h⟩
      · exact ⟨Classical.arbitrary L, fun j hj => (h₀ ⟨j,hj⟩).elim⟩
    obtain ⟨a,he⟩ := descends (fun y => f y i) (fun x => e x i) K (by
      intro y y' x x' hy hx
      exact h y y' x x'
        ((hb _ _ _).mpr (fun j hj => by rw [hi j hj]; exact hy))
        ((ha _ _ _).mpr (fun j hj => by rw [hi j hj]; exact hx)))
    refine ⟨fun j => if hj : j = i then hj.symm ▸ a else fun _ _ => 1, ?_⟩
    intro y x
    rw [Finset.prod_eq_single i]
    · simpa using he y x
    · intro j _ hj
      simp [hj]
    · simp

theorem grouped_restriction [Fintype I] [Fintype L] [Nonempty L] {U : Raw.{0} L ℂ}
    (hz : Function.Injective z) (h : Presents s X T z) (k : Presents t Y U z)
    {K : J → I → ℂ} (hk : Local s t K) (hs : ∀ y, Y y = ∑ x, K y x * X x) :
    U.Restricts T := by
  obtain ⟨e,he,ha⟩ := h
  obtain ⟨f,hf,hb⟩ := k
  obtain ⟨κ,hκ⟩ := site_factor hz e f ha hb hk
  refine ⟨κ,?_⟩
  intro v
  obtain ⟨y,rfl⟩ := f.surjective v
  rw [hf, hs, ← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun x _ => by rw [he,hκ,mul_comm]

end ATG.A.Network
