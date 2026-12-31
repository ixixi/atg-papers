module

public import ATG.A.Copying

/-! Scalar tensor-network notation. A placement records one site per index.
The cost used below is the exponential of the bit price, with value zero
on the zero tensor. We need only restriction, products and the prices of
two- and three-site diagonals. There is no hypothesis on cut ranks. -/

@[expose] public section
noncomputable section
namespace ATG.A.Network

abbrev Point := ℝ × ℝ

def length (a b : Point) : ℝ := Real.sqrt ((a.1 - b.1)^2 + (a.2 - b.2)^2)
def semi (a b c : Point) : ℝ := (length a b + length b c + length a c) / 2

inductive Shape : Type → Type 1
  | leg {I : Type} [Fintype I] (a : Point) : Shape I
  | pair {I J : Type} (s : Shape I) (t : Shape J) : Shape (I × J)
  | copies {I : Type} (n : ℕ) (s : Shape I) : Shape (Fin n → I)

infixr:70 " ⊠ₛ " => Shape.pair
open Shape Finset

def Agree {I : Type} (p : Point) : Shape I → I → I → Prop
  | @Shape.leg _ _ a, x, y => p = a → x = y
  | .pair s t, x, y => Agree p s x.1 y.1 ∧ Agree p t x.2 y.2
  | .copies _ s, x, y => ∀ i, Agree p s (x i) (y i)

variable {I J L : Type} {s : Shape I} {t : Shape J}

def Reads {D : Type} (s : Shape I) (p : Point) (r : I → D) : Prop :=
  ∀ x y, Agree p s x y → r x = r y

/-- A product of matrix entries, each depending only on input and
output coordinates at one site. Multiple factors at one site are allowed. -/
inductive Local (s : Shape I) (t : Shape J) : (J → I → ℂ) → Prop
  | single (p : Point) (K : J → I → ℂ)
      (h : ∀ y y' x x', Agree p t y y' → Agree p s x x' → K y x = K y' x') : Local s t K
  | mul {A B : J → I → ℂ} (ha : Local s t A) (hb : Local s t B) :
      Local s t (fun y x => A y x * B y x)

def pairArray (X : I → ℂ) (Y : J → ℂ) : I × J → ℂ := fun x => X x.1 * Y x.2
def powerArray (n : ℕ) (X : I → ℂ) : (Fin n → I) → ℂ := fun x => ∏ i, X (x i)

def wireArray (I : Type) [DecidableEq I] : I × I → ℂ := fun x => delta x.1 x.2
def diagArray (I : Type) [DecidableEq I] : I × I × I → ℂ :=
  fun x => if x.1 = x.2.1 ∧ x.1 = x.2.2 then 1 else 0

/-- The product rule is written for two arrays and for identical copies.
These are the unnormalized values, so unused sites have no effect. -/
structure NetworkValue where
  val {I : Type} [Fintype I] (s : Shape I) (X : I → ℂ) : ℝ
  nonneg {I : Type} [Fintype I] (s : Shape I) (X : I → ℂ) : 0 ≤ val s X
  mono {I J : Type} [Fintype I] [Fintype J] {s : Shape I} {t : Shape J}
      {K : J → I → ℂ} (X : I → ℂ) (Y : J → ℂ) (h : Local s t K)
      (e : ∀ y, Y y = ∑ x, K y x * X x) : val t Y ≤ val s X
  product {I J : Type} [Fintype I] [Fintype J] (s : Shape I) (t : Shape J)
      (X : I → ℂ) (Y : J → ℂ) :
      val (s ⊠ₛ t) (pairArray X Y) = val s X * val t Y
  power {I : Type} [Fintype I] (s : Shape I) (n : ℕ) (X : I → ℂ) :
      val (.copies n s) (powerArray n X) = val s X ^ n
  wire (a b : Point) (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
      val (leg a ⊠ₛ leg b) (wireArray I) = (Fintype.card I : ℝ) ^ length a b
  diagonal (a b c : Point) (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
      val (leg a ⊠ₛ leg b ⊠ₛ leg c) (diagArray I) = (Fintype.card I : ℝ) ^ semi a b c

variable {p : Point}

theorem Reads.fst {D : Type} {r : I → D} (h : Reads s p r) (t : Shape J) :
    Reads (s ⊠ₛ t) p (fun x => r x.1) :=
  fun _ _ hx => h _ _ hx.1

theorem Reads.snd {D : Type} {r : J → D} (h : Reads t p r) (s : Shape I) :
    Reads (s ⊠ₛ t) p (fun x => r x.2) :=
  fun _ _ hx => h _ _ hx.2

theorem Reads.fn {D E : Type} {r : I → D} (h : Reads s p r) (u : D → E) :
    Reads s p (fun x => u (r x)) :=
  fun _ _ hx => congrArg u (h _ _ hx)

theorem Reads.on_leg [Fintype I] (p : Point) : Reads (leg p : Shape I) p id :=
  fun _ _ h => h rfl

theorem Local.pre {I' J' : Type} {s' : Shape I'} {t' : Shape J'}
    {K : J → I → ℂ} (h : Local s t K) (a : I' → I) (b : J' → J)
    (ha : ∀ p x y, Agree p s' x y → Agree p s (a x) (a y))
    (hb : ∀ p x y, Agree p t' x y → Agree p t (b x) (b y)) :
    Local s' t' (fun y x => K (b y) (a x)) := by
  induction h with
  | single p K h =>
    exact .single p _ fun _ _ _ _ hy hx => h _ _ _ _ (hb _ _ _ hy) (ha _ _ _ hx)
  | mul _ _ ih ik => exact .mul ih ik

theorem Local.prod {A : Type} (Q : Finset A) {K : A → J → I → ℂ}
    (h : ∀ i, Local s t (K i)) : Local s t (fun y x => ∏ i ∈ Q, K i y x) := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact .single (0,0) _ fun _ _ _ _ _ _ => rfl
  | @insert i Q hi ih =>
    simp only [Finset.prod_insert hi]
    exact .mul (h i) ih

theorem local_delta (s : Shape I) : ∀ [_inst : DecidableEq I],
    Local s s (fun y x => delta y x) := by
  classical
  induction s with
  | leg p =>
    intro
    exact .single p _ (fun _ _ _ _ hy hx => by rw [hy rfl, hx rfl])
  | @pair I J s t ih it =>
    intro
    have l := (ih (_inst := Classical.decEq I)).pre (s' := s ⊠ₛ t) (t' := s ⊠ₛ t) Prod.fst Prod.fst
      (fun _ _ _ h => h.1) (fun _ _ _ h => h.1)
    have r := (it (_inst := Classical.decEq J)).pre (s' := s ⊠ₛ t) (t' := s ⊠ₛ t) Prod.snd Prod.snd
      (fun _ _ _ h => h.2) (fun _ _ _ h => h.2)
    convert l.mul r using 1
    funext x y
    simp [delta, Prod.ext_iff, ← ite_and, mul_ite, and_comm]
  | @copies I n s ih =>
    intro
    have h (i : Fin n) := (ih (_inst := Classical.decEq I)).pre
      (s' := copies n s) (t' := copies n s) (fun x => x i) (fun x => x i)
      (fun _ _ _ hx => hx i) (fun _ _ _ hx => hx i)
    convert Local.prod univ h using 1
    funext x y
    simp [delta, Finset.prod_ite_zero, funext_iff]

variable [Fintype I] [Fintype J]

theorem NetworkValue.relabel (H : NetworkValue) (s : Shape I) (t : Shape J)
    (X : I → ℂ) (Y : J → ℂ) (e : J ≃ I)
    (ha : ∀ p x y, Agree p t x y ↔ Agree p s (e x) (e y)) (h : ∀ y, Y y = X (e y)) :
    H.val t Y = H.val s X := by
  classical
  apply le_antisymm
  · exact H.mono X Y ((local_delta s).pre id e (fun _ _ _ h => h)
      (fun p x y h => (ha p x y).mp h)) (fun y => by simp [delta, ite_mul, h])
  · refine H.mono Y X ((local_delta t).pre id e.symm (fun _ _ _ h => h) ?_) ?_
    · intro p x y h
      rw [ha]
      simpa
    · intro x
      simp [delta, ite_mul, h]

/-- A shared index for a sum of products of three site matrices. -/
theorem NetworkValue.coherent (H : NetworkValue) (a b c : Point)
    (X : I → ℂ) (Y : J → ℂ) {D : Type} [Fintype D] [Nonempty D] [DecidableEq D]
    (K : J → I → ℂ) (A B C : J → I → D → ℂ)
    (hK : Local s t K)
    (hA : ∀ y y' x x', Agree a t y y' → Agree a s x x' → A y x = A y' x')
    (hB : ∀ y y' x x', Agree b t y y' → Agree b s x x' → B y x = B y' x')
    (hC : ∀ y y' x x', Agree c t y y' → Agree c s x x' → C y x = C y' x')
    (e : ∀ y, Y y = ∑ x, K y x * (∑ i, A y x i * B y x i * C y x i) * X x) :
    H.val t Y ≤ H.val s X * (Fintype.card D : ℝ) ^ semi a b c := by
  let u : Shape (D × D × D) := leg a ⊠ₛ leg b ⊠ₛ leg c
  have h₁ : Local (s ⊠ₛ u) t (fun y x => A y x.1 x.2.1) :=
    .single a _ fun y y' x x' hy hx => by rw [hA _ _ _ _ hy hx.1,hx.2.1 rfl]
  have h₂ : Local (s ⊠ₛ u) t (fun y x => B y x.1 x.2.2.1) :=
    .single b _ fun y y' x x' hy hx => by rw [hB _ _ _ _ hy hx.1,hx.2.2.1 rfl]
  have h₃ : Local (s ⊠ₛ u) t (fun y x => C y x.1 x.2.2.2) :=
    .single c _ fun y y' x x' hy hx => by rw [hC _ _ _ _ hy hx.1,hx.2.2.2 rfl]
  have h := (hK.pre (s' := s ⊠ₛ u) (t' := t) Prod.fst id
    (fun _ _ _ h => h.1) (fun _ _ _ h => h)).mul ((h₁.mul h₂).mul h₃)
  rw [← H.diagonal, ← H.product]
  refine H.mono _ _ h ?_
  intro y
  rw [e, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  simp [diagArray, pairArray, Fintype.sum_prod_type, mul_ite, ite_and, sum_mul, mul_sum]

end ATG.A.Network
