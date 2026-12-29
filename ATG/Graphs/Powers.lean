module

public import ATG.Graphs.Single

/-! The upper product inequality on an arbitrary list of observations, applied to powers. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {p : A → ℝ}
  {f : Evaluation}

theorem price_list (hf : LocalRules f) (hm : Multiplicative f)
    (hp : p ∈ laws A) {n : ℕ} (hn : 0 < n) (x : Fin n → A → I) (y : Fin n → A → J) :
    typePrice f (fun a i => x i a) (fun a i => y i a) p ≤
      ∑ i, typePrice f (x i) (y i) p := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    cases n with
    | zero =>
      simp only [Finset.univ_eq_empty,sum_empty,add_zero]
      apply le_of_eq
      apply typePrice_congr hf hm hp
      · intro a b
        exact ⟨fun e => congrFun e 0,fun e => funext (fun i => by fin_cases i; exact e)⟩
      intro a b
      exact ⟨fun e => congrFun e 0,fun e => funext (fun i => by fin_cases i; exact e)⟩
    | succ n =>
      let s (u : Fin (n+2) → A → I) := fun a => fun i : Fin (n+1) => u i.succ a
      let t (u : Fin (n+2) → A → J) := fun a => fun i : Fin (n+1) => u i.succ a
      have h := (join_prices hf hm (x 0) (y 0) (s x) (t y) hp).1
      refine le_trans (le_of_eq ?_) (h.trans (add_le_add le_rfl
        (ih (Nat.succ_pos _) (fun i => x i.succ) (fun i => y i.succ))))
      apply typePrice_congr hf hm hp
      · intro a b
        exact ⟨fun e => Prod.ext (congrFun e 0) (funext fun i => congrFun e i.succ),
          fun e => funext (Fin.cases (congrArg Prod.fst e) (congrFun (congrArg Prod.snd e)))⟩
      intro a b
      exact ⟨fun e => Prod.ext (congrFun e 0) (funext fun i => congrFun e i.succ),
        fun e => funext (Fin.cases (congrArg Prod.fst e) (congrFun (congrArg Prod.snd e)))⟩

theorem gain_power (hf : Both f) (hp : p ∈ laws A) {x : A → I} {y : A → J}
    (hi : Function.Injective (pair x y)) (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] :
    gain f (observed T x) (observed T y) (independent T p) ≤
      Fintype.card T * gain f x y p := by
  let e := (Fintype.equivFin T).symm
  let a := fun i (w : T → A) => w (e i)
  have h := independent_law T hp
  have hs (i) : marginal (a i) (independent T p) = p := by
    funext v
    have he := independent_term T hp (e i) (fun z => if z = v then 1 else 0)
    simpa [marginal,a,mul_ite] using he
  have ht := price_list hf.1.1 hf.1.2 h Fintype.card_pos (fun i => x ∘ a i) (fun i => y ∘ a i)
  have hx : ∀ u v : T → A, (fun i => x (a i u)) = (fun i => x (a i v)) ↔
      observed T x u = observed T x v :=
    fun _ _ => ⟨fun h => funext fun t => by obtain ⟨i,rfl⟩ := e.surjective t; exact congrFun h i,
      fun h => funext fun i => congrFun h (e i)⟩
  have hy : ∀ u v : T → A, (fun i => y (a i u)) = (fun i => y (a i v)) ↔
      observed T y u = observed T y v :=
    fun _ _ => ⟨fun h => funext fun t => by obtain ⟨i,rfl⟩ := e.surjective t; exact congrFun h i,
      fun h => funext fun i => congrFun h (e i)⟩
  erw [typePrice_congr hf.1.1 hf.1.2 h hx hy] at ht
  simp only [← typePrice_push hf.1.1 hf.1.2 x y (a _) h,hs,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at ht
  rw [gain_score _ _ _ (independent_simple T hi),independent_score T hp,
    gain_score _ _ _ hi,mul_sub]
  linarith only [ht]

open ATG.B ATG.B.Cycle

theorem uniform_path_gap :
    ∃ b : ℝ, 0 < b ∧ ∀ f : Evaluation, System f → b < threeGain (middle f) (1/3) (1/3) := by
  obtain ⟨m,hm,s,hs,hgap⟩ := fixed_type_gap 1000 (by norm_num)
  let V := ZMod (2*m)
  let Q := V × ATG.A.Word 1000
  let T := Positions V V
  let j := simulation Prod.fst (endpoint s) 0 1 (2 : Fin 3)
  have hx := simulation_injective Prod.fst (endpoint s) bits_path hs
  have hr := simulation_rectangle Prod.fst (endpoint s) bits_path bits_simple
  have hd : 0 < (Fintype.card Q:ℝ) := by exact_mod_cast Fintype.card_pos
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hn : 0 < (Fintype.card T:ℝ) := by exact_mod_cast Fintype.card_pos
  have he : 0 < (Fintype.card (T → Fin 3):ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨Fintype.card Q * (log 2 / 2) / Fintype.card (T → Fin 3) / Fintype.card T,
    by positivity,fun f hf => ?_⟩
  have h₁ := premium_rectangle hf.2 (observed T leftBit) (observed T rightBit) j hx hr
  have hh : premium (middle f) ((observed T leftBit) ∘ j) ((observed T rightBit) ∘ j) =
      premium (middle f) Prod.fst (endpoint s) :=
    premium_congr hf.2.1.1 hf.2.1.2 (simulation_left_eq _ _ bits_path)
      (simulation_right_eq _ _ bits_path)
  rw [hh] at h₁
  have h₂ := gain_power hf.2 flat_law bits_simple T
  rw [show independent T (flat (Fin 3)) = flat (T → Fin 3) by
    funext w; simp [independent,flat],gain_flat hf.2.1.1 hf.2.1.2] at h₂
  have ha : threeGain (middle f) (1/3) (1/3) = gain (middle f) leftBit rightBit (flat (Fin 3)) := by
    rw [gain_score _ _ _ bits_simple,← bits_gain hf.2 flat_law]
    simp [flat,one_div]
  rw [ha,div_lt_iff₀ hn,div_lt_iff₀ he]
  have ha' := (mul_lt_mul_of_pos_left (hgap f hf) hd).trans_le h₁
  linarith only [ha',mul_le_mul_of_nonneg_left h₂ he.le]

end ATG.Graphs
