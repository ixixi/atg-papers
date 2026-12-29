module

public import ATG.Graphs.Edges

/-! Comparing a transitive incidence pattern with any family of its edges.
The number of possible translates is bounded by counting pairs. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs
open ATG.A Finset Real
open scoped Classical

variable {G D I J : Type} [Group G] [Fintype G] [Fintype D]

def Homogeneous (l : G → I) : Prop :=
  ∀ g a b, l a = l b → l (g*a) = l (g*b)

omit [Fintype G] in
theorem Homogeneous.cancel {l : G → I} (hl : Homogeneous l) {g a b : G}
    (h : l (g*a) = l (g*b)) : l a = l b := by
  simpa using hl g⁻¹ _ _ h

def volume (a : D → I) : ℕ := (univ.image a).card

theorem volume_pos [Nonempty D] (a : D → I) : 0 < volume a :=
  card_pos.mpr (univ_nonempty.image a)

def extent (a : D → I) : ℝ := log (volume a)

def translates (l : G → I) (p : D → G) (i : I) : Finset G :=
  univ.filter fun g => ∃ d, l (g * p d) = i

theorem translates_bound {l : G → I} (hl : Homogeneous l) (p : D → G) (i : I) :
    (translates l p i).card * volume l ≤ Fintype.card G * volume (l ∘ p) := by
  let U := translates l p i
  let V := univ.image l
  let W := univ.image (l ∘ p)
  by_cases hi : ∃ a, l a = i
  · obtain ⟨a,rfl⟩ := hi
    have hd (g : U) : ∃ d, l (g.val * p d) = l a := (mem_filter.mp g.property).2
    have hy (y : V) : ∃ b, l b = y.val := by obtain ⟨b,_,hb⟩ := mem_image.mp y.property; exact ⟨b,hb⟩
    choose d hd using hd
    choose b hb using hy
    let code : U × V → G × W := fun z => (b z.2 * a⁻¹ * z.1.val,
      ⟨l (p (d z.1)),mem_image.mpr ⟨_,mem_univ _,rfl⟩⟩)
    have recov (g : U) (y : V) : l ((b y * a⁻¹ * g.val) * p (d g)) = y.val := by
      rw [mul_assoc,hl _ _ _ (hd g)]
      simpa using hb y
    have inj : Function.Injective code := by
      rintro ⟨g,y⟩ ⟨g',y'⟩ he
      have h₁ : b y * a⁻¹ * g.val = b y' * a⁻¹ * g'.val := congrArg Prod.fst he
      have h₂ : l (p (d g)) = l (p (d g')) := congrArg (fun t => t.2.val) he
      have h₃ : y = y' := by
        apply Subtype.ext
        rw [← recov g y,← recov g' y',h₁]
        exact hl _ _ _ h₂
      subst y'
      exact Prod.ext (Subtype.ext (mul_left_cancel h₁)) rfl
    have h := Fintype.card_le_of_injective code inj
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at h
    exact h
  have he : translates l p i = ∅ := by
    apply eq_empty_of_forall_notMem
    intro g h
    obtain ⟨d,hd⟩ := (mem_filter.mp h).2
    exact hi ⟨_,hd⟩
  simp [he]

variable [Fintype I] [Fintype J]

def width (l : G → I) (p : D → G) : ℕ :=
  univ.sup fun i => (translates l p i).card

theorem width_pos [Nonempty D] (l : G → I) (p : D → G) : 0 < width l p := by
  obtain ⟨d⟩ := ‹Nonempty D›
  have hm : (1:G) ∈ translates l p (l (p d)) := mem_filter.mpr ⟨mem_univ _,d,by simp⟩
  exact (card_pos.mpr ⟨_,hm⟩).trans_le (le_sup (f := fun i => (translates l p i).card) (mem_univ _))

theorem log_width [Nonempty D] {l : G → I} (hl : Homogeneous l) (p : D → G) :
    log (width l p) + extent l ≤ log (Fintype.card G) + extent (l ∘ p) := by
  have : Nonempty I := ⟨l 1⟩
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup univ univ_nonempty (fun i => (translates l p i).card)
  have hb : (width l p : ℝ) * volume l ≤ (Fintype.card G : ℝ) * volume (l ∘ p) := by
    rw [width,hi]
    exact_mod_cast translates_bound hl p i
  have h₁ := width_pos l p
  have h₂ := volume_pos l
  have h₃ := volume_pos (l ∘ p)
  have h₄ := Fintype.card_pos (α := G)
  have h := log_le_log (by positivity) hb
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at h
  exact h

variable {f : Evaluation}

def fee (f : Evaluation) (l : D → I) (r : D → J) : ℝ :=
  (3/2:ℝ) * log (f (edges l r))

theorem edges_pos [Nonempty D] (hf : LocalRules f) (hp : Multiplicative f)
    (l : D → I) (r : D → J) : 0 < f (edges l r) := by
  apply lt_of_lt_of_le zero_lt_one (weighted_pos (original_weight.mpr ⟨hf,hp⟩) ?_)
  obtain ⟨d⟩ := ‹Nonempty D›
  intro he
  simpa [edges] using congrFun (congrFun (congrFun he (l d)) d) (r d)

/-- A finite inequality with no asymptotic error. Both endpoint maps on
the full orbit must be homogeneous for the same left action. -/
theorem orbit_bound [Nonempty D] (hf : LocalRules f) (hp : Multiplicative f)
    {l : G → I} {r : G → J} (hl : Homogeneous l) (hr : Homogeneous r) (p : D → G) :
    fee f (l ∘ p) (r ∘ p) - extent (l ∘ p) - extent (r ∘ p) / 2 ≤
      fee f l r - extent l - extent r / 2 := by
  let a := Prod.map (l ∘ p) (id : G → G)
  let b := Prod.map (r ∘ p) (id : G → G)
  let m := fun d : D × G => d.2 * p d.1
  have h := edges_transfer hf hp (width_pos r p) l r a b m Prod.snd
    (translates l p) (translates r p)
    (L := width l p)
    (fun i => le_sup (f := fun i => (translates l p i).card) (mem_univ i))
    (fun j => le_sup (f := fun j => (translates r p j).card) (mem_univ j))
    (by
      rintro ⟨d,g⟩ ⟨e,u⟩ he (hg : g = u)
      subst u
      exact Prod.ext (hl.cancel he) rfl)
    (by
      rintro ⟨d,g⟩ ⟨e,u⟩ he (hg : g = u)
      subst u
      exact Prod.ext (hr.cancel he) rfl)
    (fun d => ⟨mem_filter.mpr ⟨mem_univ _,d.1,rfl⟩,mem_filter.mpr ⟨mem_univ _,d.1,rfl⟩⟩)
  unfold a b at h
  rw [edges_blocks hf hp] at h
  have h₁ := edges_pos hf hp (l ∘ p) (r ∘ p)
  have h₂ := edges_pos hf hp l r
  have h₃ := Fintype.card_pos (α:=G)
  have h₄ := width_pos l p
  have h₅ := width_pos r p
  have hs := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_rpow (by positivity), log_rpow (by positivity)] at hs
  unfold fee
  linarith [log_width hl p,log_width hr p]

end ATG.Graphs
