module

public import ATG.Graphs.EmpiricalMatching

/-! The two orientations of the copying argument always refer to one
fixed price on the original tensor. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A Finset Real
open scoped Classical

def reverseSites (f : Evaluation) : Evaluation :=
  fun {_ _ _} [_] [_] [_] T => f (fun i j k => T k j i)

def Both (f : Evaluation) : Prop :=
  (LocalRules f ∧ Multiplicative f) ∧
  LocalRules (reverseSites f) ∧ Multiplicative (reverseSites f)

variable {G I J : Type} [Fintype G] [Fintype I] [Fintype J] {f : Evaluation}

theorem both_reverse (hf : Both f) : Both (reverseSites f) := ⟨hf.2,hf.1⟩

theorem fee_reverse (f : Evaluation) (l : G → I) (r : G → J) :
    fee (reverseSites f) r l = fee f l r := by
  have he : (fun i g j => edges r l j g i) = edges l r := by
    funext i g j
    simp [edges,and_comm]
  rw [fee,fee]
  change (3/2:ℝ) * log (f (fun i g j => edges r l j g i)) = _
  rw [he]

theorem star_price [Nonempty G] (hf : LocalRules f)
    (l : G → I) (r : G → J) (hr : ∀ g h, r g = r h) : fee f l r = extent l := by
  let U := univ.image l
  let a : ↥U → U := id
  let c := fun _ : ↥U => ()
  have he : edges a c = wire ↥U := by
    funext i g j
    simp [edges,wire,delta,a,c]
  have hh : f (edges l r) = f (edges a c) := by
    apply le_antisymm
    · exact edges_le hf.1 _ _ _ _ (fun g => ⟨l g,mem_image_of_mem _ (mem_univ _)⟩)
        (fun _ _ h => congrArg Subtype.val h) (fun g h _ => hr g h)
    have hex (i : U) : ∃ g, l g = i.val := by
      obtain ⟨g,_,hg⟩ := mem_image.mp i.property
      exact ⟨g,hg⟩
    choose p hp using hex
    exact edges_le hf.1 _ _ _ _ p
      (fun g h ht => Subtype.ext ((hp g).symm.trans (ht.trans (hp h)))) (fun _ _ _ => rfl)
  have hw : f (wire ↥U) = (Fintype.card U:ℝ) ^ (2/3:ℝ) := hf.2.2 _
  have hv : Fintype.card U = volume l := Fintype.card_coe _
  have hp' := volume_pos l
  rw [fee,hh,he,hw,hv,log_rpow (by positivity),extent]
  ring

variable [Group G]


abbrev fibreInc (l : G → I) : {g // l g = l 1} → G := Subtype.val

omit [Fintype I] [Fintype J] in
theorem fibre_bound {l : G → I} {r : G → J} (hl : Homogeneous l) (hr : Homogeneous r) :
    volume (fun g => (l g,r g)) ≤ volume l * volume (r ∘ fibreInc l) := by
  let U := univ.image (fun g => (l g,r g))
  let V := univ.image l
  let W := univ.image (r ∘ fibreInc l)
  have hu (a : U) : ∃ g, (l g,r g) = a.val := by
    obtain ⟨g,_,hg⟩ := mem_image.mp a.property
    exact ⟨g,hg⟩
  have hv (b : V) : ∃ g, l g = b.val := by
    obtain ⟨g,_,hg⟩ := mem_image.mp b.property
    exact ⟨g,hg⟩
  choose x hx using hu
  choose y hy using hv
  let p : U → V := fun a => ⟨l (x a),mem_image_of_mem _ (mem_univ _)⟩
  have hp (a) : l ((y (p a))⁻¹ * x a) = l 1 := by
    have h : l (y (p a)) = l (x a) := hy (p a)
    simpa using (hl (y (p a))⁻¹ _ _ h).symm
  let q : U → W := fun a =>
    ⟨_,mem_image_of_mem _ (mem_univ (⟨_,hp a⟩ : {g // l g = l 1}))⟩
  have hi : Function.Injective (fun a => (p a,q a)) := by
    intro a b h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    apply Subtype.ext
    rw [← hx,← hx]
    apply Prod.ext (congrArg Subtype.val h₁)
    have h₃ : r ((y (p a))⁻¹ * x a) = r ((y (p b))⁻¹ * x b) := congrArg Subtype.val h₂
    rw [h₁] at h₃
    exact hr.cancel h₃
  have h := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at h
  unfold volume
  convert h using 3

/-- The finite entropy bound for every homogeneous pair. -/
theorem homogeneous_dominance (hf : Both f) {l : G → I} {r : G → J}
    (hl : Homogeneous l) (hr : Homogeneous r) :
    (extent l + extent r + extent (fun g => (l g,r g))) / 2 ≤ fee f l r := by
  have : Nonempty {g // l g = l 1} := ⟨⟨1,rfl⟩⟩
  have hs : ∀ g h, (l ∘ fibreInc l) g = (l ∘ fibreInc l) h :=
    fun g h => g.property.trans h.property.symm
  have hu := orbit_bound hf.1.1 hf.1.2 hl hr (fibreInc l)
  rw [← fee_reverse, star_price hf.2.1 _ _ hs] at hu
  have he : extent (l ∘ fibreInc l) = 0 := by
    have he : univ.image (l ∘ fibreInc l) = {l 1} := by
      ext y
      constructor
      · intro h
        obtain ⟨g,_,rfl⟩ := mem_image.mp h
        exact mem_singleton.mpr g.property
      intro h
      exact mem_image.mpr ⟨⟨1,rfl⟩,mem_univ _,(mem_singleton.mp h).symm⟩
    simp [extent,volume,he]
  have hlog : extent (fun g => (l g,r g)) ≤ extent l + extent (r ∘ fibreInc l) := by
    have ha := volume_pos (fun g => (l g,r g))
    have hb := volume_pos l
    have hc := volume_pos (r ∘ fibreInc l)
    unfold extent
    rw [← log_mul (by positivity) (by positivity),← Nat.cast_mul]
    exact log_le_log (by positivity) (by exact_mod_cast fibre_bound hl hr)
  linarith [hu,hlog,he]

variable {D : Type} [Fintype D] [DecidableEq D]

theorem class_dominance (hf : Both f) (x : D → I) (y : D → J) :
    (extent (permWord x) + extent (permWord y) +
      extent (permWord (fun d => (x d,y d)))) / 2 ≤ classFee f x y := by
  have he : ∀ g h, permWord (fun d => (x d,y d)) g = permWord (fun d => (x d,y d)) h ↔
      (permWord x g,permWord y g) = (permWord x h,permWord y h) := by
    intro g h
    rw [Prod.mk.injEq]
    exact ⟨fun ht => ⟨funext fun d => congrArg Prod.fst (congrFun ht d),
      funext fun d => congrArg Prod.snd (congrFun ht d)⟩,
      fun ⟨h₁,h₂⟩ => funext fun d => Prod.ext (congrFun h₁ d) (congrFun h₂ d)⟩
  rw [extent_congr he]
  exact homogeneous_dominance hf (perm_homogeneous x) (perm_homogeneous y)

open ATG.Types Filter Topology

theorem empirical_dominance [Nonempty D] (hf : Both f) (x : D → I) (y : D → J) :
    (entropy (empirical x) + entropy (empirical y) +
      entropy (empirical (fun d => (x d,y d)))) / 2 ≤ empiricalFee f x y := by
  apply le_of_tendsto_of_tendsto
    ((((extent_tendsto x).add (extent_tendsto y)).add
      (extent_tendsto (fun d => (x d,y d)))).div_const 2)
    (empiricalFee_tendsto hf.1.1 hf.1.2 x y)
  filter_upwards with n
  have h := div_le_div_of_nonneg_right (class_dominance hf (copies x n) (copies y n))
    (show 0 ≤ (n:ℝ) * Fintype.card D by positivity)
  rw [← add_div,← add_div,div_right_comm]
  exact h

end ATG.Graphs
