module

public import ATG.Graphs.Independent

/-! An induced three-edge path simulates any simple graph by deterministic
tests on independent copies of the original graph. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.Types ATG.A ATG.B.Cycle Real Finset
open scoped Classical

variable {E I J D A B : Type} {x : E → I} {y : E → J} {z a b : E}

def Path (x : E → I) (y : E → J) (z a b : E) : Prop :=
  y a = y z ∧ x b = x z ∧ ∀ e, x e = x a → y e ≠ y b

theorem row_ne (h : Path x y z a b) : x z ≠ x a :=
  fun he => h.2.2 b (h.2.1.trans he) rfl

theorem column_ne (h : Path x y z a b) : y z ≠ y b := by
  intro he
  exact h.2.2 a rfl (h.1.trans he)

def pathCell (z a b : E) : Bool → Bool → E
  | false,false => z
  | false,true => b
  | true,_ => a

def selectBit (u v : I) : Bool → I
  | false => u
  | true => v

theorem bit_injective {u v : I} (h : u ≠ v) : Function.Injective (selectBit u v) := by
  rintro (_|_) (_|_) <;> simp [selectBit,h,Ne.symm h]

theorem path_cell (h : Path x y z a b) (s t : Bool) (ht : ¬(s = true ∧ t = true)) :
    x (pathCell z a b s t) = selectBit (x z) (x a) s ∧
    y (pathCell z a b s t) = selectBit (y z) (y b) t ∧
    ∀ p : E → ℝ, p (pathCell z a b s t) = cell (p z) (p a) (p b) s t := by
  cases s <;> cases t <;> simp_all [pathCell,selectBit,cell,h.1,h.2.1]

variable (l : D → A) (r : D → B)

def simulation (z a b : E) (d : D) (t : Positions A B) : E :=
  pathCell z a b (marked B (l d) t) (encoded (supportOf l r) (r d) t)

theorem compatible (d : D) (t : Positions A B) :
    ¬(marked B (l d) t = true ∧ encoded (supportOf l r) (r d) t = true) := by
  have he : supportOf l r (l d) (r d) := ⟨d,rfl,rfl⟩
  rcases t with ⟨k,_|_⟩|t <;> simp [marked,encoded]
  rintro rfl
  exact he

theorem simulation_left (h : Path x y z a b) (d : D) :
    observed (Positions A B) x (simulation l r z a b d) =
      selectBit (x z) (x a) ∘ marked B (l d) :=
  funext fun t => (path_cell h _ _ (compatible l r d t)).1

theorem simulation_right (h : Path x y z a b) (d : D) :
    observed (Positions A B) y (simulation l r z a b d) =
      selectBit (y z) (y b) ∘ encoded (supportOf l r) (r d) :=
  funext fun t => (path_cell h _ _ (compatible l r d t)).2.1

theorem simulation_left_eq (h : Path x y z a b) (d e : D) :
    observed (Positions A B) x (simulation l r z a b d) =
      observed (Positions A B) x (simulation l r z a b e) ↔ l d = l e := by
  rw [simulation_left l r h,simulation_left l r h]
  exact ⟨fun he => marked_injective B (funext fun t =>
    bit_injective (row_ne h) (congrFun he t)),fun he => by rw [he]⟩

theorem simulation_right_eq (h : Path x y z a b) (d e : D) :
    observed (Positions A B) y (simulation l r z a b d) =
      observed (Positions A B) y (simulation l r z a b e) ↔ r d = r e := by
  rw [simulation_right l r h,simulation_right l r h]
  exact ⟨fun he => encoded_injective (supportOf l r) (funext fun t =>
    bit_injective (column_ne h) (congrFun he t)),fun he => by rw [he]⟩

theorem simulation_injective (h : Path x y z a b) (hs : Function.Injective (pair l r)) :
    Function.Injective (simulation l r z a b) := by
  intro d e he
  exact hs (Prod.ext ((simulation_left_eq l r h d e).mp (congrArg (observed _ x) he))
    ((simulation_right_eq l r h d e).mp (congrArg (observed _ y) he)))

theorem simulation_rectangle (h : Path x y z a b) (hi : Function.Injective (pair x y)) :
    Rectangle (observed (Positions A B) x) (observed (Positions A B) y)
      (simulation l r z a b) := by
  intro d e w hx hy
  have he : supportOf l r (l d) (r e) := by
    by_contra hn
    rw [simulation_left l r h d] at hx
    rw [simulation_right l r h e] at hy
    let t : Positions A B := .inl (l d,false)
    have h₁ : x (w t) = x a := by simpa [t,observed,marked,selectBit] using (congrFun hx t).symm
    have h₂ : y (w t) = y b := by simpa [t,observed,encoded,selectBit,hn] using (congrFun hy t).symm
    exact h.2.2 _ h₁ h₂
  obtain ⟨c,hc,hr⟩ := he
  exact ⟨c,independent_simple (Positions A B) hi
    (Prod.ext (((simulation_left_eq l r h c d).mpr hc).trans hx)
      (((simulation_right_eq l r h c e).mpr hr).trans hy))⟩

variable [Fintype A] [Fintype B]

theorem simulation_mass (h : Path x y z a b) (p : E → ℝ) (d : D) :
    independent (Positions A B) p (simulation l r z a b d) =
      edgeMass A B (p z) (p a) (p b) := by
  have he : supportOf l r (l d) (r d) := ⟨d,rfl,rfl⟩
  apply Eq.trans _ ((test_mass (supportOf l r) (l d) (r d) (p z) (p a) (p b)).trans (ite_eq_left he))
  exact prod_congr rfl fun t _ => (path_cell h _ _ (compatible l r d t)).2.2 p

variable [Fintype D] [DecidableEq D] [Nonempty D] [Fintype E] [Fintype I] [Fintype J]
  {f : Evaluation} {p : E → ℝ}

theorem path_power_gain (h : Path x y z a b) (hi : Function.Injective (pair x y))
    (hs : Function.Injective (pair l r)) (hf : Both f) (hp : p ∈ laws E) :
    Fintype.card (Positions A B) * score x y p +
      Fintype.card D * edgeMass A B (p z) (p a) (p b) * premium f l r ≤
      Fintype.card (Positions A B) * fee f x y := by
  let T := Positions A B
  let j := simulation l r z a b
  have he : premium f ((observed T x) ∘ j) ((observed T y) ∘ j) = premium f l r :=
    premium_congr hf.1.1 hf.1.2 (simulation_left_eq l r h) (simulation_right_eq l r h)
  have ht := rectangle_gain hf (independent_simple T hi) (simulation_injective l r h hs)
    (simulation_rectangle l r h hi) (independent_law T hp) (simulation_mass l r h p)
  rw [independent_score T hp,he] at ht
  exact ht.trans_eq (fee_power hf.1.1 hf.1.2 x y T)

theorem path_gap (h : Path x y z a b) (hi : Function.Injective (pair x y))
    (hp : p ∈ laws E) (hz : 0 < p z) (ha : 0 < p a) (hb : 0 < p b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : Evaluation, System f →
      score x y p + ε < fee (middle f) x y := by
  obtain ⟨m,hm,s,hs,hgap⟩ := fixed_type_gap 1000 (by norm_num)
  let V := ZMod (2*m)
  let Q := V × ATG.A.Word 1000
  let N := Fintype.card (Positions V V)
  let t := Fintype.card Q * edgeMass V V (p z) (p a) (p b)
  have ht : 0 < t := success_pos Q V V hz ha hb
  have hn : (0:ℝ) < N := by
    have hN : 0 < N := Fintype.card_pos
    exact_mod_cast hN
  have hl : 0 < log 2 := log_pos (by norm_num)
  refine ⟨t * (log 2 / 2) / N,by positivity,fun f hf => ?_⟩
  have h₁ := path_power_gain Prod.fst (endpoint s) h hi hs hf.2 hp
  have h₂ := mul_lt_mul_of_pos_left (hgap f hf) ht
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ hn]
  change (N:ℝ) * score x y p + t * _ ≤ (N:ℝ) * _ at h₁
  linarith

/-- The gap is chosen before both the price and the competing law. -/
theorem strict_graph [Nonempty E] (h : Path x y z a b) (hi : Function.Injective (pair x y)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : Evaluation, System f → ∀ p ∈ laws E,
      score x y p + ε < fee (middle f) x y := by
  obtain ⟨p,hp,hm⟩ := exists_max_score x y
  have hpos (e : E) := (ATG.B.optimizer_weights x y hp hm e).1
  obtain ⟨ε,hε,he⟩ := path_gap h hi hp (hpos z) (hpos a) (hpos b)
  exact ⟨ε,hε,fun f hf q hq => (add_le_add (hm hq) le_rfl).trans_lt (he f hf)⟩

end ATG.Graphs
