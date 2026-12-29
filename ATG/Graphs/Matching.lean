module

public import ATG.Graphs.OrbitBound

/-! Matching several copies of a common variable. At finite length the
correction is expressed using the cardinalities of the marginal orbits. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs
open ATG.A Finset Real
open scoped Classical

variable {G D I J K : Type} [Fintype G] [Fintype D] {f : Evaluation}

theorem volume_map_prod (a : D → I) (b : G → J) :
    volume (Prod.map a b) = volume a * volume b := by
  have he : univ.image (Prod.map a b) = (univ.image a) ×ˢ (univ.image b) := by
    ext ⟨i,j⟩
    simp [and_comm,Prod.map_apply]
  unfold volume
  convert (congrArg card he).trans (card_product _ _) using 4

theorem extent_prod [Nonempty D] [Nonempty G] (a : D → I) (b : G → J) :
    extent (Prod.map a b) = extent a + extent b := by
  have h := volume_pos a
  have g := volume_pos b
  rw [extent, volume_map_prod, Nat.cast_mul, log_mul (by positivity) (by positivity)]
  rfl

theorem volume_mono {a : D → I} {b : D → J}
    (h : ∀ d e, a d = a e → b d = b e) : volume b ≤ volume a := by
  have hex (v : univ.image b) : ∃ e, b e = v.val := by
    obtain ⟨e,_,he⟩ := mem_image.mp v.property
    exact ⟨e,he⟩
  choose p hp using hex
  let toA : ↥(univ.image b) → ↥(univ.image a) := fun i => ⟨a (p i),mem_image_of_mem _ (mem_univ _)⟩
  have hi : Function.Injective toA := by
    intro i j he
    apply Subtype.ext
    rw [← hp i,← hp j]
    exact h _ _ (congrArg Subtype.val he)
  simpa [volume] using Fintype.card_le_of_injective toA hi

theorem extent_congr {a : D → I} {b : D → J}
    (h : ∀ d e, a d = a e ↔ b d = b e) : extent a = extent b :=
  congrArg (fun n : ℕ => log n)
    (le_antisymm (volume_mono (fun d e => (h d e).mpr)) (volume_mono (fun d e => (h d e).mp)))

variable [Fintype I] [Fintype J] [Fintype K]

theorem fee_congr {I' : Type} [Fintype I'] (hm : MonotoneLocal f)
    {a : D → I} {b : D → J} {a' : D → I'} {b' : D → K}
    (ha : ∀ d e, a d = a e ↔ a' d = a' e) (hb : ∀ d e, b d = b e ↔ b' d = b' e) :
    fee f a b = fee f a' b' := by
  have he : f (edges a b) = f (edges a' b') :=
    le_antisymm (edges_le hm _ _ _ _ id (fun d e => (ha d e).mpr) (fun d e => (hb d e).mpr))
      (edges_le hm _ _ _ _ id (fun d e => (ha d e).mp) (fun d e => (hb d e).mp))
  rw [fee,fee,he]

theorem fee_mul {I' : Type} [Fintype I'] [Nonempty G] [Nonempty D] (hf : LocalRules f)
    (hp : Multiplicative f) (l : G → I) (r : G → J) (a : D → I') (b : D → K) :
    fee f (Prod.map l a) (Prod.map r b) = fee f l r + fee f a b := by
  rw [fee,fee,fee]
  rw [edges_mul hp,log_mul (edges_pos hf hp l r).ne' (edges_pos hf hp a b).ne',mul_add]

variable [Group G]

omit [Fintype G] [Fintype I] [Fintype J] in
theorem Homogeneous.prod {a : G → I} {b : G → J} (ha : Homogeneous a) (hb : Homogeneous b) :
    Homogeneous (Prod.map a b) := by
  intro g x y h
  exact Prod.ext (ha _ _ _ (congrArg Prod.fst h)) (hb _ _ _ (congrArg Prod.snd h))

theorem match_pair (hf : LocalRules f) (hp : Multiplicative f)
    {z : G → I} {x : G → J} {y : G → K}
    (hz : Homogeneous z) (hx : Homogeneous x) (hy : Homogeneous y) :
    fee f z (fun g => (x g,y g)) ≤ fee f z x + fee f z y - extent z -
      (extent x + extent y - extent (fun g => (x g,y g))) / 2 := by
  have h := orbit_bound hf hp (hz.prod hz) (hx.prod hy) (fun g => (g,g))
  have he : ∀ g h, (z g,z g) = (z h,z h) ↔ z g = z h := by simp
  change fee f (fun g => (z g,z g)) (fun g => (x g,y g)) - extent (fun g => (z g,z g)) -
      extent (fun g => (x g,y g)) / 2 ≤ _ at h
  rw [fee_congr hf.1 he (fun _ _ => Iff.rfl), extent_congr he,fee_mul hf hp, extent_prod,
    extent_prod] at h
  linarith

variable {T : Type} {Y : T → Type} [∀ i, Fintype (Y i)]

theorem match_family (hf : LocalRules f) (hp : Multiplicative f)
    {z : G → I} (hz : Homogeneous z) (x : ∀ i, G → Y i) (hx : ∀ i, Homogeneous (x i))
    (s : Finset T) (hs : s.Nonempty) (a : G → K)
    (ha : ∀ g h, a g = a h ↔ ∀ i ∈ s, x i g = x i h) :
    fee f z a - extent z - extent a / 2 ≤
      ∑ i ∈ s, (fee f z (x i) - extent z - extent (x i) / 2) := by
  induction s using Finset.induction_on generalizing K with
  | empty => simp at hs
  | @insert i s hi ih =>
    by_cases hc : s.Nonempty
    · let b := fun g => fun j : ↥s => x j.val g
      have hb : ∀ g h, b g = b h ↔ ∀ j ∈ s, x j g = x j h := by
        intro g h
        exact ⟨fun he j hj => congrFun he ⟨j,hj⟩,fun he => funext fun j => he j j.property⟩
      have ht : Homogeneous b := by
        intro g j k he
        apply (hb _ _).mpr
        exact fun i hi => hx i _ _ _ ((hb j k).mp he i hi)
      have hu : ∀ g h, a g = a h ↔ (x i g,b g) = (x i h,b h) := by
        intro g h
        rw [ha,Prod.mk.injEq,hb]
        simp
      have ht' := match_pair hf hp hz (hx i) ht
      have hstep := ih hc b hb
      rw [fee_congr hf.1 (fun _ _ => Iff.rfl) hu,extent_congr hu,sum_insert hi]
      linarith
    · rw [not_nonempty_iff_eq_empty] at hc
      subst s
      have h : ∀ g k, a g = a k ↔ x i g = x i k := by simpa using ha
      rw [fee_congr hf.1 (fun _ _ => Iff.rfl) h,extent_congr h]
      simp

/-- The common coordinate is read at the first site. Each entropy in
the finite comparison is the logarithm of a marginal orbit size. -/
theorem match_all [Fintype T] [Nonempty T] (hf : LocalRules f) (hp : Multiplicative f)
    {z : G → I} (hz : Homogeneous z) (x : ∀ i, G → Y i) (hx : ∀ i, Homogeneous (x i)) :
    fee f z (fun g i => x i g) ≤ (∑ i, fee f z (x i)) - (Fintype.card T - (1:ℝ)) * extent z -
      ((∑ i, extent (x i)) - extent (fun g i => x i g)) / 2 := by
  have h := match_family hf hp hz x hx univ univ_nonempty (fun g i => x i g)
    (by intro g k; simp [funext_iff])
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_div] at h
  linarith

end ATG.Graphs
