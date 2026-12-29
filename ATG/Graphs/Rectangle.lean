module

public import ATG.Graphs.Samples

/-! Propagating an empirical excess certified on a rectangle of the
support to a real law on the whole graph. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {D E I J : Type}

def Rectangle (l : E → I) (r : E → J) (j : D → E) : Prop :=
  ∀ a b e, l (j a) = l e → r (j b) = r e → e ∈ Set.range j

variable {l : E → I} {r : E → J} {p : E → ℝ} {w : ℝ}

def onSample (n : ℕ) (j : D → E) (h : ∀ d, p (j d) = w)
    (u : Fin (samples n w) × D) : Sample n p :=
  ⟨j u.2,Fin.cast (congrArg (samples n) (h u.2).symm) u.1⟩

theorem onSample_inj (n : ℕ) {j : D → E} (hj : Function.Injective j) (h : ∀ d, p (j d) = w) :
    Function.Injective (onSample n j h) := by
  rintro ⟨u,a⟩ ⟨v,b⟩ he
  have hab : a = b := hj (congrArg Sigma.fst he)
  subst b
  have huv : u.val = v.val := congrArg (fun t => t.2.val) he
  exact Prod.ext (Fin.ext huv) rfl

theorem onSample_range (n : ℕ) {j : D → E} (h : ∀ d, p (j d) = w)
    (u : Sample n p) (hu : u.1 ∈ Set.range j) : u ∈ Set.range (onSample n j h) := by
  obtain ⟨e,t⟩ := u
  obtain ⟨d,rfl⟩ := (show e ∈ Set.range j from hu)
  exact ⟨(Fin.cast (congrArg (samples n) (h d)) t,d),rfl⟩

theorem onSample_rectangle (n : ℕ) {j : D → E} (hj : Rectangle l r j)
    (h : ∀ d, p (j d) = w) :
    Rectangle (l ∘ Sigma.fst) (r ∘ Sigma.fst) (onSample n j h) := by
  intro a b e ha hb
  exact onSample_range n h e (hj a.2 b.2 e.1 ha hb)

variable [Fintype D] [Nonempty D] [DecidableEq D] [Fintype E] [Fintype I] [Fintype J]
  {f : Evaluation}

theorem scaled_gain {s k a b x c : ℝ} (hs : 0 < s)
    (he : a = k / s) (h : k*c*x ≤ s*b) :
    c*a*x ≤ b := by
  rw [he]
  field_simp
  linarith

theorem lifted_gain {U : Type} [Fintype U] [Nonempty U] [DecidableEq U]
    (hf : Both f) (hi : Function.Injective (pair l r))
    (j : D → E) (u : U → E) {k : ℕ} (hk : 0 < k)
    (a : Fin k × D → U) (ha : Function.Injective a)
    (hr : Rectangle (l ∘ u) (r ∘ u) a) (hu : ∀ d, u (a d) = j d.2)
    (d : D) (htally : tally u (j d) = k) :
    score l r (empirical u) + Fintype.card D * empirical u (j d) *
      premium f (l ∘ j) (r ∘ j) ≤ fee f l r := by
  have : NeZero k := ⟨hk.ne'⟩
  have ht := premium_rectangle hf (l ∘ u) (r ∘ u) a ha hr
  have hx : (l ∘ u) ∘ a = copies (l ∘ j) k := funext fun z => congrArg l (hu z)
  have hy : (r ∘ u) ∘ a = copies (r ∘ j) k := funext fun z => congrArg r (hu z)
  rw [hx,hy,premium_copies hf.1.1 hf.1.2 _ _ hk,premium_observation f hi u,
    Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at ht
  have hc : 0 < (Fintype.card U:ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_trans _ (empiricalFee_le hf.1.1 hf.1.2 l r u)
  have hq : empirical u (j d) = k / (Fintype.card U:ℝ) := by rw [empirical,htally]
  exact le_sub_iff_add_le'.mp (scaled_gain hc hq ht)

theorem sample_gain (hf : Both f) (hi : Function.Injective (pair l r))
    {j : D → E} (hj : Function.Injective j) (hr : Rectangle l r j)
    (h : ∀ d, p (j d) = w) (n : ℕ) (d : D) :
    let q := empirical (Sigma.fst : Sample n p → E)
    score l r q + Fintype.card D * q (j d) * premium f (l ∘ j) (r ∘ j) ≤ fee f l r := by
  have : Nonempty E := Nonempty.map j ‹Nonempty D›
  have : Nonempty (Sample n p) := sample_nonempty _ _
  exact lifted_gain hf hi j (Sigma.fst : Sample n p → E) (Nat.succ_pos _)
    (onSample n j h) (onSample_inj n hj h) (onSample_rectangle n hr h) (fun _ => rfl)
    d ((sample_tally n p _).trans (congrArg (samples n) (h d)))

theorem rectangle_gain (hf : Both f) (hi : Function.Injective (pair l r))
    {j : D → E} (hj : Function.Injective j) (hr : Rectangle l r j)
    (hp : p ∈ laws E) (h : ∀ d, p (j d) = w) :
    score l r p + Fintype.card D * w * premium f (l ∘ j) (r ∘ j) ≤ fee f l r := by
  let d := Classical.arbitrary D
  have hs := sample_limit hp
  have ht := (continuous_score l r).continuousAt.tendsto.comp hs
  have hu := (tendsto_pi_nhds.mp hs (j d)).const_mul (Fintype.card D:ℝ)
  rw [h d] at hu
  apply le_of_tendsto (ht.add (hu.mul_const (premium f (l ∘ j) (r ∘ j))))
  exact Eventually.of_forall fun n => sample_gain hf hi hj hr h n d

end ATG.Graphs
