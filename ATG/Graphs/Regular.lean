module

public import ATG.Graphs.Rows

/-! On a homogeneous graph the forbidden mass gives the full mutual
information. In particular this applies to every joint type class. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types ATG.B.Cycle Filter Topology Real Finset Equiv
open scoped Classical

variable {G I J : Type} [Group G] [Fintype G] [Fintype I] [Fintype J]
  {x : G → I} {y : G → J} {f : Evaluation}

omit [Fintype I] [Fintype J] [Fintype G] in
theorem Homogeneous.both (hx : Homogeneous x) (hy : Homogeneous y) :
    Homogeneous (pair x y) := by
  intro g a b h
  exact Prod.ext (hx _ _ _ (congrArg Prod.fst h)) (hy _ _ _ (congrArg Prod.snd h))

omit [Fintype I] in
theorem Homogeneous.tally_eq (hx : Homogeneous x) (a b : G) : tally x (x a) = tally x (x b) := by
  apply tally_transport _ _ _ (Equiv.mulLeft (b*a⁻¹))
  intro g
  change _ ↔ x (b*a⁻¹*g) = x b
  have h : b*a⁻¹*a = b := by group
  exact ⟨fun he => by rw [hx _ _ _ he,h],fun he => hx.cancel (he.trans (congrArg x h.symm))⟩

theorem regular_mass (hx : Homogeneous x) (g : G) :
    marginal x (flat G) (x g) = exp (-extent x) := by
  have hv := volume_pos x
  have h : volume x * tally x (x g) = Fintype.card G := by
    calc
      _ = ∑ _i ∈ univ.image x, tally x (x g) := by simp [volume]
      _ = ∑ i ∈ univ.image x, tally x i := by
          apply sum_congr rfl
          intro i hi
          obtain ⟨a,_,rfl⟩ := mem_image.mp hi
          exact hx.tally_eq g a
      _ = ∑ i, tally x i := by
          apply sum_subset (subset_univ _)
          exact fun i _ hi => tally_absent x i (fun a he => hi (mem_image.mpr ⟨a,mem_univ _,he⟩))
      _ = _ := tally_sum x
  rw [← empirical_marginal,empirical,extent,exp_neg,exp_log (by positivity),
    ← one_div,div_eq_div_iff (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast h

theorem regular_entropy (hx : Homogeneous x) :
    entropy (marginal x (flat G)) = extent x := by
  rw [entropy_observe]
  simp only [regular_mass hx,log_exp,← sum_mul,(flat_law (E:=G)).2,one_mul,neg_neg]


def absent (x : G → I) (y : G → J) (g : G) (j : J) :=
  decide (¬ supportOf x y (x g) j)

theorem regular_absent (hx : Homogeneous x) (hy : Homogeneous y) (g : G) :
    1 - missingMass y (flat G) (absent x y g) =
      exp (-(extent x + extent y - extent (pair x y))) := by
  have h (j : J) : (if absent x y g j = false then marginal y (flat G) j else 0) =
      marginal (pair x y) (flat G) (x g,j) * exp (extent (pair x y) - extent y) := by
    by_cases hj : supportOf x y (x g) j
    · rw [ite_eq_left (by simp [absent,hj])]
      obtain ⟨a,ha,rfl⟩ := hj
      rw [← ha,show (x a,y a) = pair x y a from rfl,regular_mass (hx.both hy),regular_mass hy,
        ← exp_add]
      congr 1
      ring
    have hh : ∀ a, pair x y a ≠ (x g,j) :=
      fun a ha => hj ⟨a,congrArg Prod.fst ha,congrArg Prod.snd ha⟩
    rw [ite_eq_right (by simp [absent,hj]),← empirical_marginal,empirical,tally_absent _ _ hh]
    simp
  have ht := (marginal_mem (absent x y g ∘ y) (flat_law (E:=G))).2
  rw [Fintype.sum_bool] at ht
  rw [missingMass,show 1 - marginal (absent x y g ∘ y) (flat G) true =
      marginal (absent x y g ∘ y) (flat G) false by linarith, push_twice,marginal]
  trans ∑ j, marginal (pair x y) (flat G) (x g,j) * exp (extent (pair x y) - extent y)
  · apply sum_congr rfl
    intro j _
    convert h j using 2
  simp only [← sum_mul,row_pair_sum,regular_mass hx,← exp_add]
  congr 1
  ring

theorem regular_bound (hf : Both f) (hx : Homogeneous x) (hy : Homogeneous y) :
    coefficient f * (extent x + extent y - extent (pair x y)) ≤
      deficit f x y (flat G) := by
  have hr (i : I) : ∃ g : G, i ∈ Set.range x → x g = i := by
    by_cases hi : i ∈ Set.range x
    · exact ⟨_,fun _ => hi.choose_spec⟩
    exact ⟨1, fun h => False.elim (hi h)⟩
  choose a ha using hr
  have hb (i : I) (g : G) (h : x g = i) : absent x y (a i) (y g) = false := by
    have : supportOf x y (x (a i)) (y g) := ⟨g,h.trans (ha i ⟨g,h⟩).symm,rfl⟩
    simp [absent,this]
  have hc (i : I) : missingMass y (flat G) (absent x y (a i)) < 1 := by
    rw [← sub_pos,regular_absent hx hy]
    exact exp_pos _
  have hh := forbidden_bound hf flat_law (fun i => absent x y (a i)) hb hc
  simpa only [regular_absent hx hy,log_exp,neg_neg,← sum_mul,
    (marginal_mem x (flat_law (E:=G))).2,one_mul] using hh



theorem regular_transitive [DecidableEq G] (hf : Both f)
    (hx : Homogeneous x) (hy : Homogeneous y) (ht : ∀ a b, MapsEdge x y a b) :
    coefficient f * (extent x + extent y - extent (pair x y)) ≤
      extent x + extent y - fee f x y := by
  have he : empirical (id : G → G) = flat G := by rw [empirical_marginal,marginal_id]
  have hh := regular_bound hf hx hy
  rw [deficit,regular_entropy hx,regular_entropy hy,← he,typePrice_empirical hf.1.1 hf.1.2] at hh
  rw [← transitive_exact hf.1.1 hf.1.2 ht]
  exact hh

variable {D : Type}

omit [Fintype I] [Fintype J] in
theorem word_transitive (l : D → I) (r : D → J) (a b : Perm D) :
    MapsEdge (permWord l) (permWord r) a b := by
  let t := b*a⁻¹
  exact ⟨arrowCongr t (Equiv.refl _),arrowCongr t (Equiv.refl _),Equiv.mulLeft t,
    show b*a⁻¹*a = b by group,fun _ => rfl,fun _ => rfl⟩

theorem class_bound [Fintype D] [DecidableEq D] (hf : Both f) (l : D → I) (r : D → J) :
    coefficient f * (extent (permWord l) + extent (permWord r) - extent (permWord (pair l r))) ≤
      extent (permWord l) + extent (permWord r) - classFee f l r := by
  rw [← extent_congr (perm_pair_fibres l r)]
  exact regular_transitive hf (perm_homogeneous l) (perm_homogeneous r) (word_transitive l r)


end ATG.Graphs
