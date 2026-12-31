module

public import ATG.Graphs.Transitive
public import ATG.B.Optimizer

/-! A graph with a strict price gap above the maximum of the entropy
objective. Charges are converted to natural units at this point. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Finset Real

variable {E I J : Type} [Fintype E] [Fintype I] [Fintype J] {m : ℕ}

def flat (E : Type) [Fintype E] : E → ℝ := fun _ => (Fintype.card E : ℝ)⁻¹

theorem flat_law [Nonempty E] : flat E ∈ laws E := by
  have h : (0:ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  exact ⟨fun _ => by unfold flat; positivity,by simp [flat, h.ne']⟩

theorem flat_entropy [Nonempty E] : entropy (flat E) = log (Fintype.card E) := by
  have h : (0:ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  rw [entropy_eq]
  simp [flat, log_inv, h.ne']

theorem flat_fst [Nonempty E] [Nonempty I] :
    marginal Prod.fst (flat (E × I)) = flat E := by
  classical
  have hi : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  funext x
  rw [marginal,Fintype.sum_prod_type,sum_comm]
  simp [flat,hi.ne']

variable [NeZero m] [Nonempty J]

theorem flat_endpoint (s : J → ZMod m) :
    marginal (endpoint s) (flat (ZMod (2*m) × J)) = flat (ZMod (2*m)) := by
  let e : Equiv.Perm (ZMod (2*m) × J) :=
    { toFun := fun x => (endpoint s x,x.2)
      invFun := fun x => (x.1-stepSize s x.2,x.2)
      left_inv := by rintro ⟨x,j⟩; simp [endpoint]
      right_inv := by rintro ⟨x,j⟩; simp [endpoint] }
  apply Eq.trans _ (flat_fst (I:=J))
  funext x
  exact Fintype.sum_equiv e _ _ fun _ => rfl

theorem flat_max (s : J → ZMod m) :
    IsMaxOn (score Prod.fst (endpoint s)) (laws _) (flat (ZMod (2*m) × J)) := by
  rw [B.max_score_iff _ _ flat_law]
  have h₁ : (0:ℝ) < Fintype.card (ZMod (2*m) × J) := by exact_mod_cast Fintype.card_pos
  have h₂ : (0:ℝ) < Fintype.card (ZMod (2*m)) := by exact_mod_cast Fintype.card_pos
  refine ⟨(Fintype.card (ZMod (2*m) × J):ℝ)⁻¹ * (Fintype.card (ZMod (2*m)):ℝ)⁻¹ *
    (Fintype.card (ZMod (2*m)):ℝ)⁻¹,by positivity,fun e => ?_⟩
  rw [B.weight, flat_fst, flat_endpoint]
  rfl

theorem flat_score {k : ℕ} (r : J ≃ Fin (2^k)) (s : J → ZMod m) :
    score Prod.fst (endpoint s) (flat (ZMod (2*m) × J)) =
      log 2 * ((3/2:ℝ) * logb 2 (2*m) + k/2) := by
  have hc : Fintype.card J = 2^k := (Fintype.card_congr r).trans (Fintype.card_fin _)
  rw [score,flat_fst,flat_endpoint, flat_entropy, flat_entropy, Fintype.card_prod, hc,ZMod.card]
  push_cast
  have hp : (0:ℝ)<m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  rw [log_mul (by positivity) (by positivity), log_pow, logb]
  have hl : 0 < log 2 := log_pos (by norm_num)
  field_simp
  ring

def charge (f : Evaluation) (T : Triple I J E) : ℝ := log 2 * bits (f T)

omit [Nonempty J] [Fintype J] [NeZero m] in
/-- In particular one finite graph works for every extension, with
all edge laws and the same positive lower bound. -/
theorem fixed_entropy_gap (k : ℕ) (hk : 1000 ≤ k) :
    ∃ m : ℕ, ∃ _ : NeZero m, ∃ s : Word k → ZMod m,
      Function.Injective (fun e => (e.1, endpoint s e)) ∧
      (∀ e e', MapsEdge Prod.fst (endpoint s) e e') ∧
      IsMaxOn (score Prod.fst (endpoint s)) (laws _) (flat _) ∧
      ∀ f : Evaluation, WalshRules f → ∀ p ∈ laws (ZMod (2*m) × Word k),
        score Prod.fst (endpoint s) p + log 2 / 2 < charge f (circulant s) := by
  obtain ⟨m',l,h₀,r,hn,hm,hi,hp⟩ := fixed_circulant_gap k hk
  let s := shifts l (2*m'+1) r
  refine ⟨l,h₀,s,simple_circulant s hi,edge_transitive hn (by positivity) hm r,flat_max s,?_⟩
  intro f hf p h
  have hscore : score Prod.fst (endpoint s) p ≤ score Prod.fst (endpoint s) (flat _) := flat_max s h
  rw [flat_score r s] at hscore
  have h₁ := mul_lt_mul_of_pos_left (hp f hf) (log_pos (by norm_num : (1:ℝ)<2))
  unfold charge
  unfold s at *
  linarith

end ATG.Graphs
