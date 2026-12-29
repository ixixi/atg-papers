module

public import ATG.Graphs.Premium
public import ATG.Graphs.Transitive

/-! Symmetrizing an arbitrary exact type under endpoint-preserving
automorphisms. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A Equiv Real Finset
open scoped Classical

variable {D E I J : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  [Fintype I] [Fintype J] {f : Evaluation}

theorem classFee_many_fin (hf : LocalRules f) (hp : Multiplicative f)
    (C : ℝ) (n : ℕ) (a : Fin n × D → I) (b : Fin n × D → J)
    (h : ∀ k, C ≤ classFee f (fun d => a (k,d)) (fun d => b (k,d))) :
    n * C ≤ classFee f a b := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact fee_nonneg hf hp _ _
  | succ n ih =>
    let one : D ≃ Fin 1 × D := ⟨fun d => (0,d),Prod.snd,fun _ => rfl,by rintro ⟨i,d⟩; exact Prod.ext (Subsingleton.elim _ _) rfl⟩
    let e : (Fin n × D ⊕ D) ≃ Fin (n+1) × D :=
      (Equiv.sumCongr (Equiv.refl _) one).trans
        ((sumProdDistrib _ _ _).symm.trans (prodCongr finSumFinEquiv (Equiv.refl _)))
    let x := fun p => a (e (.inl p))
    let y := fun p => b (e (.inl p))
    let u := fun d => a (e (.inr d))
    let v := fun d => b (e (.inr d))
    have h₁ := ih x y (fun k => h (k.castAdd 1))
    have h₂ : C ≤ classFee f u v := h (Fin.natAdd n (0:Fin 1))
    have h₃ := classFee_concat hf hp x y u v
    have hx : ∀ d, a (e d) = Sum.elim x u d := by rintro (z|z) <;> rfl
    have hy : ∀ d, b (e d) = Sum.elim y v d := by rintro (z|z) <;> rfl
    rw [classFee_reindex hf hp e hx hy] at h₃
    push_cast
    linarith

theorem classFee_many (hf : LocalRules f) (hp : Multiplicative f)
    (C : ℝ) (a : E × D → I) (b : E × D → J)
    (h : ∀ k, C ≤ classFee f (fun d => a (k,d)) (fun d => b (k,d))) :
    Fintype.card E * C ≤ classFee f a b := by
  let e := Equiv.prodCongr (Fintype.equivFin E).symm (Equiv.refl D)
  have ht := classFee_many_fin hf hp C (Fintype.card E) (a ∘ e) (b ∘ e)
    (fun k => h ((Fintype.equivFin E).symm k))
  exact ht.trans_eq (classFee_reindex hf hp e (fun _ => rfl) (fun _ => rfl))

omit [Fintype E] [Fintype I] [Fintype J] [DecidableEq E] in
def Preserves (l : E → I) (r : E → J) (p : Perm E) : Prop :=
  (∀ a b, l a = l b ↔ l (p a) = l (p b)) ∧
  (∀ a b, r a = r b ↔ r (p a) = r (p b))

abbrev Symmetries (l : E → I) (r : E → J) := {p : Perm E // Preserves l r p}

variable {l : E → I} {r : E → J}

omit [Fintype E] [Fintype I] [Fintype J] [DecidableEq E] in
theorem symmetry_id (l : E → I) (r : E → J) : Nonempty (Symmetries l r) :=
  ⟨⟨Equiv.refl _,fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩⟩

omit [Fintype E] [Fintype I] [Fintype J] [DecidableEq E] in
theorem symmetry_move {a b : E} (h : MapsEdge l r a b) :
    ∃ p : Symmetries l r, p.val a = b := by
  obtain ⟨u,v,t,ht,hu,hv⟩ := h
  exact ⟨⟨t,fun x y => by rw [hu,hu,u.injective.eq_iff],
    fun x y => by rw [hv,hv,v.injective.eq_iff]⟩,ht⟩

omit [Fintype E] [Fintype I] [Fintype J] [DecidableEq E] in
def composeSymm (p : Symmetries l r) : Perm (Symmetries l r) :=
  Equiv.subtypeEquiv (Equiv.mulLeft p.val) fun q =>
    show Preserves l r q ↔ Preserves l r (p.val*q) by
      simp only [Preserves,Perm.mul_apply,← p.property.1,← p.property.2]

def balancedWord (l : E → I) (r : E → J) (w : D → E) (p : Symmetries l r × D) : E :=
  p.1.val (w p.2)

omit [DecidableEq D] [Fintype I] in
theorem tally_transport (x : D → I) (a b : I) (e : Perm D) (h : ∀ d, x d = a ↔ x (e d) = b) :
    tally x a = tally x b := Fintype.card_congr (subtypeEquiv e h)

omit [Fintype I] [Fintype J] [DecidableEq D] in
theorem balanced_tally (h : ∀ a b, MapsEdge l r a b) (w : D → E) (a b : E) :
    tally (balancedWord l r w) a = tally (balancedWord l r w) b := by
  obtain ⟨p,hp⟩ := symmetry_move (h a b)
  apply tally_transport _ _ _ (prodCongr (composeSymm p) (Equiv.refl D))
  intro y
  change balancedWord l r w y = a ↔ p.val (balancedWord l r w y) = b
  rw [← hp,p.val.injective.eq_iff]

theorem symmetrize (hf : LocalRules f) (hp : Multiplicative f)
    (l : E → I) (r : E → J) (w : D → E) :
    Fintype.card (Symmetries l r) * classFee f (l ∘ w) (r ∘ w) ≤
      classFee f (l ∘ balancedWord l r w) (r ∘ balancedWord l r w) := by
  apply classFee_many hf hp
  intro p
  apply le_of_eq
  apply fee_congr hf.1
  · intro g k
    exact ⟨fun h => funext fun d => (p.property.1 _ _).mp (congrFun h d),
      fun h => funext fun d => (p.property.1 _ _).mpr (congrFun h d)⟩
  intro g k
  exact ⟨fun h => funext fun d => (p.property.2 _ _).mp (congrFun h d),
    fun h => funext fun d => (p.property.2 _ _).mpr (congrFun h d)⟩

theorem classFee_transitive [Nonempty E] [Nonempty D]
    (hf : LocalRules f) (hp : Multiplicative f)
    (h : ∀ a b, MapsEdge l r a b) (w : D → E) :
    classFee f (l ∘ w) (r ∘ w) ≤ Fintype.card D * empiricalFee f l r := by
  let a := Classical.arbitrary E
  let u := balancedWord l r w
  let k := tally u a
  have hn : tally u = tally (copies (id : E → E) k) := by
    funext b
    rw [tally_copies,balanced_tally h w b a]
    have he : tally id b = 1 := by simp [tally]
    rw [he,mul_one]
  obtain ⟨e,he⟩ := tally_equiv hn
  have hcard := Fintype.card_congr e
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin] at hcard
  have : Nonempty (Symmetries l r) := symmetry_id l r
  have hc : (0:ℝ) < Fintype.card (Symmetries l r) := by exact_mod_cast Fintype.card_pos
  have hk : 0 < k := Nat.pos_of_ne_zero (by
    intro ht
    rw [ht,zero_mul] at hcard
    exact (Nat.mul_pos Fintype.card_pos Fintype.card_pos).ne' hcard)
  have h' := symmetrize hf hp l r w
  have hb : classFee f (l ∘ u) (r ∘ u) = batch f l r k :=
    classFee_reindex hf hp e (fun d => congrArg l (he d)) (fun d => congrArg r (he d))
  have hu := (div_le_iff₀ (show 0 < (k:ℝ) * Fintype.card E by
    have := Fintype.card_pos (α:=E)
    positivity)).mp (batch_le hf hp l r hk)
  rw [← Nat.cast_mul, ← hcard, Nat.cast_mul] at hu
  apply le_of_mul_le_mul_left _ hc
  exact (h'.trans_eq hb).trans (hu.trans_eq (by ring))

end ATG.Graphs
