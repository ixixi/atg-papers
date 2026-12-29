module

public import ATG.Cancellation.MultiBlocks

@[expose] public section
noncomputable section

/-! Recording the third effect componentwise without simplicity or spanning. -/

namespace ATG.Cancellation.Multi

open Module LinearMap Stab
open scoped TensorProduct Classical

variable {I V A B C : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
  (X : I → V) (R : A →ₗ[ℂ] B →ₗ[ℂ] C)

variable [Fintype I] [DecidableEq I]

local notation "G" => Changes (I → A) (I → B) (V ⊗[ℂ] C)

theorem diagonal_mem (hx : ∀ i, X i ≠ 0) {g : G} (hg : g ∈ LinearMap.ker (tangent (mixed X R)))
    (i : I) : diag R i g ∈ effects R := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ (hx i)
  let proj : V ⊗[ℂ] C →ₗ[ℂ] C :=
    (TensorProduct.lid ℂ C).toLinearMap.comp (TensorProduct.map l LinearMap.id)
  let lift := TensorProduct.mk ℂ V C (X i)
  refine ⟨((LinearMap.proj i).comp (g.1.comp (LinearMap.single ℂ _ i)),
    (LinearMap.proj i).comp (g.2.1.comp (LinearMap.single ℂ _ i)),
    proj.comp (g.2.2.comp lift)), ?_, rfl⟩
  apply LinearMap.mem_ker.mpr
  ext a b
  change diag R i g a b + proj (g.2.2 (X i ⊗ₜ[ℂ] R a b)) = 0
  have h := congrArg proj (diagonal_equation X R hg i a b)
  rw [map_add, map_zero] at h
  simpa only [proj, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, hl, one_smul] using h

/-- Record the common effect on each component. -/
def record (hx : ∀ i, X i ≠ 0) :
    LinearMap.ker (tangent (mixed X R)) →ₗ[ℂ] (ColumnClass X → effects R) where
  toFun g q := ⟨diag R q.out g.val, diagonal_mem X R hx g.property q.out⟩
  map_add' g h := by funext q; apply Subtype.ext; exact map_add (diag R q.out) g.val h.val
  map_smul' c g := by funext q; apply Subtype.ext; exact map_smul (diag R q.out) c g.val

theorem record_surjective (hx : ∀ i, X i ≠ 0) : Function.Surjective (record X R hx) := by
  classical
  intro f
  have hw (q : ColumnClass X) :
      ∃ h ∈ LinearMap.ker (tangent R), onInputs R h = (f q).val := (f q).property
  choose h hh he using hw
  have hproj (q : ColumnClass X) : ∃ p : V →ₗ[ℂ] V, ∀ i,
      p (X i) = (if columnClass X i = q then (1 : ℂ) else 0) • X i :=
    lineAlgebra_indicator X q
  choose p hp using hproj
  let g : G := (LinearMap.pi (fun i => (h (columnClass X i)).1.comp (LinearMap.proj i)),
    LinearMap.pi (fun i => (h (columnClass X i)).2.1.comp (LinearMap.proj i)),
    ∑ q, TensorProduct.map (p q) (h q).2.2)
  have hs (i : I) (c : C) : g.2.2 (X i ⊗ₜ[ℂ] c) =
      X i ⊗ₜ[ℂ] ((h (columnClass X i)).2.2 c) := by
    simp [g, LinearMap.sum_apply, hp, ite_smul, TensorProduct.ite_tmul]
  have hg : g ∈ LinearMap.ker (tangent (mixed X R)) := by
    rw [LinearMap.mem_ker]
    apply LinearMap.ext; intro a; apply LinearMap.ext; intro b
    rw [tangent_apply, mixed_apply, mixed_apply, mixed_apply, map_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [hs, ← TensorProduct.tmul_add, ← TensorProduct.tmul_add]
    change X i ⊗ₜ[ℂ] tangent R (h (columnClass X i)) (a i) (b i) = 0
    simp [LinearMap.mem_ker.mp (hh _)]
  refine ⟨⟨g,hg⟩, ?_⟩
  funext q
  apply Subtype.ext
  change diag R q.out g = (f q).val
  rw [← he q]
  ext a b
  simp [diag_apply, g, columnClass_out, onInputs_apply]

theorem record_zero_iff (hx : ∀ i, X i ≠ 0) (g : ker (tangent (mixed X R))) :
    record X R hx g = 0 ↔ g.val.2.2 ∈ ker (N (mixed X R)) := by
  constructor
  · intro hz
    apply mem_ker.mpr
    apply LinearMap.ext; intro a; apply LinearMap.ext; intro b
    change g.val.2.2 (mixed X R a b) = 0
    rw [mixed_apply,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    have hi : diag R i g.val = 0 := by
      rw [← diagonal_constant X R g.property (columnClass_out X (columnClass X i))]
      exact congrArg Subtype.val (congrFun hz (columnClass X i))
    simpa only [hi,LinearMap.zero_apply,TensorProduct.tmul_zero,zero_add] using
      diagonal_equation X R g.property i (a i) (b i)
  · intro h
    funext q
    apply Subtype.ext
    change diag R q.out g.val = 0
    ext a b
    apply column_injective (𝕜 := ℂ) (hx q.out)
    have he := LinearMap.congr_fun (LinearMap.congr_fun (mem_ker.mp h)
      (Pi.single q.out a)) (Pi.single q.out b)
    change g.val.2.2 (mixed X R _ _) = 0 at he
    rw [mixed_single_right,Pi.single_eq_same] at he
    change X q.out ⊗ₜ[ℂ] diag R q.out g.val a b = X q.out ⊗ₜ[ℂ] (0 : C)
    simpa only [he,add_zero,TensorProduct.tmul_zero] using
      diagonal_equation X R g.property q.out a b

theorem tangent_eq (g : Changes A B C) :
    tangent R g = L R g.1 + M R g.2.1 + N R g.2.2 := rfl

theorem tangent_parts (g : Changes A B C) (hz : g.2.2 ∈ ker (N R)) :
    g ∈ ker (tangent R) ↔ (g.1,-g.2.1) ∈ ker (diff R) := by
  rw [mem_ker,tangent_eq,mem_ker.mp hz,add_zero,diff_ker]
  simp only [map_neg,← sub_neg_eq_add,sub_eq_zero]

def recordEquiv (hx : ∀ i, X i ≠ 0) :
    ker (record X R hx) ≃ₗ[ℂ] (ker (diff (mixed X R)) × ker (N (mixed X R))) where
  toFun w := by
    have hz := (record_zero_iff X R hx _).mp (mem_ker.mp w.property)
    exact (⟨(w.val.val.1,-w.val.val.2.1),(tangent_parts _ _ hz).mp w.val.property⟩,
      ⟨w.val.val.2.2,hz⟩)
  invFun w := by
    let v : G := (w.1.val.1,-w.1.val.2,w.2.val)
    have ht : v ∈ ker (tangent (mixed X R)) :=
      (tangent_parts _ v w.2.property).mpr (by simp only [v,neg_neg]; exact w.1.property)
    exact ⟨⟨v,ht⟩,mem_ker.mpr ((record_zero_iff X R hx _).mpr w.2.property)⟩
  map_add' a b := by
    apply Prod.ext
    · apply Subtype.ext
      exact Prod.ext rfl (neg_add _ _)
    · rfl
  map_smul' t a := by
    apply Prod.ext
    · apply Subtype.ext
      exact Prod.ext rfl (smul_neg _ _).symm
    · rfl
  left_inv w := by
    apply Subtype.ext; apply Subtype.ext
    exact Prod.ext rfl (Prod.ext (neg_neg _) rfl)
  right_inv w := by
    apply Prod.ext
    · apply Subtype.ext
      exact Prod.ext rfl (neg_neg _)
    · rfl

def outputCount : ℕ := finrank ℂ V * finrank ℂ C *
  (finrank ℂ V * finrank ℂ C - finrank ℂ (Submodule.span ℂ (Set.range X)) *
    finrank ℂ (thirdSupport R LinearMap.id))

theorem product_dimension (E F : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F] :
    finrank ℂ (E × F) = finrank ℂ E + finrank ℂ F := Module.finrank_prod

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
  [FiniteDimensional ℂ C]

omit [DecidableEq I] in
theorem tangent_dimension (hx : ∀ i, X i ≠ 0) :
    finrank ℂ (ker (tangent (mixed X R))) =
      Fintype.card I ^ 2 * delta R + outputCount X R + h R * count X +
      finrank ℂ (effects R) * finrank ℂ (lineAlgebra X) := by
  have hd := LinearMap.finrank_range_add_finrank_ker (K := ℂ)
    (V := ker (tangent (mixed X R))) (V₂ := ColumnClass X → effects R) (record X R hx)
  rw [← hd, range_eq_top.mpr (record_surjective X R hx),
    finrank_top, Stab.function_dimension (ColumnClass X) (effects R), ← lineAlgebra_finrank X,
    (recordEquiv X R hx).finrank_eq,
    product_dimension (ker (diff (mixed X R))) (ker (N (mixed X R))),
    diff_dimension X R hx, output_freedom, mixed_output_rank,
    Module.finrank_tensorProduct, outputCount]
  ring

end ATG.Cancellation.Multi

/-! Simultaneous three-way equalities and the dimension of the vanishing-input space. -/

namespace ATG.Cancellation.Multi

open Module LinearMap
open scoped TensorProduct Classical

variable {I V A B C : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
  (X : I → V) (R : A →ₗ[ℂ] B →ₗ[ℂ] C)

local notation "E" => A →ₗ[ℂ] B →ₗ[ℂ] C

def triple : Changes A B C →ₗ[ℂ] (E) × (E) where
  toFun g := (L R g.1 - N R g.2.2, M R g.2.1 - N R g.2.2)
  map_add' _ _ := by simp [add_sub_add_comm]
  map_smul' _ _ := by simp [smul_sub]

theorem triple_ker (g : Changes A B C) :
    g ∈ ker (triple R) ↔ L R g.1 = N R g.2.2 ∧ M R g.2.1 = N R g.2.2 := by
  rw [mem_ker,Prod.ext_iff]
  simp [triple,sub_eq_zero]

theorem triple_apply (g : Changes A B C) (a : A) (b : B) :
    (triple R g).1 a b = R (g.1 a) b - g.2.2 (R a b) ∧
    (triple R g).2 a b = R a (g.2.1 b) - g.2.2 (R a b) := ⟨rfl,rfl⟩

variable [Fintype I]

theorem radical_power {U : Submodule ℂ A} {W : Submodule ℂ (I → A)}
    (h : ∀ x, x ∈ W ↔ ∀ i, x i ∈ U) [FiniteDimensional ℂ A] :
    finrank ℂ W = Fintype.card I * finrank ℂ U := by
  let e : W ≃ₗ[ℂ] (I → U) :=
    { toFun x i := ⟨x.val i,(h _).mp x.property i⟩
      invFun f := ⟨fun i => (f i).val,(h _).mpr (fun i => (f i).property)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [e.finrank_eq,Stab.function_dimension]

theorem left_radical (hx : ∀ i, X i ≠ 0) (a : I → A) :
    a ∈ ker (mixed X R) ↔ ∀ i, a i ∈ ker R := by
  simp only [mem_ker]
  constructor
  · intro he i
    apply LinearMap.ext; intro b
    apply column_injective (𝕜 := ℂ) (hx i)
    have h := LinearMap.congr_fun he (Pi.single i b)
    rw [Stab.mixed_single_right] at h
    simpa using h
  · intro h
    apply LinearMap.ext; intro b
    simp [h]

theorem right_radical (hx : ∀ i, X i ≠ 0) (b : I → B) :
    b ∈ ker (mixed X R).flip ↔ ∀ i, b i ∈ ker R.flip := by
  simp only [mem_ker]
  constructor
  · intro he i
    apply LinearMap.ext; intro a
    apply column_injective (𝕜 := ℂ) (hx i)
    have h := LinearMap.congr_fun he (Pi.single i a)
    rw [LinearMap.flip_apply,Stab.mixed_single_left] at h
    simpa using h
  · intro h
    have hs (i : I) (a : A) : R a (b i) = 0 := LinearMap.congr_fun (h i) a
    apply LinearMap.ext; intro a
    simp [hs]

theorem delta_mixed [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] (hx : ∀ i, X i ≠ 0) :
    delta (mixed X R) = Fintype.card I ^ 2 * delta R := by
  rw [delta,delta,radical_power (left_radical X R hx),radical_power (right_radical X R hx),
    Stab.function_dimension,Stab.function_dimension]
  ring

end ATG.Cancellation.Multi

/-! Component records for simultaneous adjoint triples. -/

namespace ATG.Cancellation.Multi

open Module LinearMap
open scoped TensorProduct Classical

variable {I V A B C : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
  (X : I → V) (R : A →ₗ[ℂ] B →ₗ[ℂ] C)

def project : ker (triple R) →ₗ[ℂ] ker (tangent R) where
  toFun g := ⟨(g.val.1,0,-g.val.2.2),by
    have he := ((triple_ker R _).mp g.property).1
    simp [mem_ker,tangent_eq,he]⟩
  map_add' x y := by apply Subtype.ext; simp [add_comm]
  map_smul' t x := by apply Subtype.ext; simp

variable [Fintype I] [DecidableEq I]

local notation "G" => Changes (I → A) (I → B) (V ⊗[ℂ] C)
local notation "J" => ker (triple (mixed X R))

theorem projected_input (g : J) (i : I) :
    Stab.diag R i (project (mixed X R) g).val = L R (entry g.val.1 i i) := by
  ext a b
  simp [Stab.diag_apply,project,L,entry]

theorem projected_common (hx : ∀ i, X i ≠ 0) (g : J) (i : I) :
    Stab.diag R i (project (mixed X R) g).val ∈ common R := by
  have hm := diagonal_mem X R hx (project (mixed X R) g).property i
  rw [effects_eq] at hm
  refine ⟨⟨⟨entry g.val.1 i i,(projected_input X R g i).symm⟩,?_⟩,hm.2⟩
  rw [projected_input]
  refine ⟨entry g.val.2.1 i i,?_⟩
  have he := (triple_ker _ _).mp g.property
  have he' := he.2.trans he.1.symm
  ext a b
  apply column_injective (𝕜 := ℂ) (hx i)
  have hh := LinearMap.congr_fun (LinearMap.congr_fun he' (Pi.single i a)) (Pi.single i b)
  change mixed X R _ (g.val.2.1 _) = mixed X R (g.val.1 _) _ at hh
  rw [Stab.mixed_single_left,Stab.mixed_single_right] at hh
  exact hh

def tripleRecord (hx : ∀ i, X i ≠ 0) : J →ₗ[ℂ] (ColumnClass X → common R) where
  toFun g q := ⟨_,projected_common X R hx g q.out⟩
  map_add' g k := by
    funext q; apply Subtype.ext
    exact congrArg (fun v : effects R => v.val) (congrFun (map_add ((record X R hx).comp (project (mixed X R))) g k) q)
  map_smul' t g := by
    funext q; apply Subtype.ext
    exact congrArg (fun v : effects R => v.val) (congrFun (map_smul ((record X R hx).comp (project (mixed X R))) t g) q)

theorem triple_zero_iff (hx : ∀ i, X i ≠ 0) (g : J) :
    tripleRecord X R hx g = 0 ↔ g.val.2.2 ∈ ker (N (mixed X R)) := by
  have he : tripleRecord X R hx g = 0 ↔ record X R hx (project (mixed X R) g) = 0 :=
    ⟨fun h => funext fun q => Subtype.ext (congrArg (fun v : common R => v.val) (congrFun h q)),
     fun h => funext fun q => Subtype.ext (congrArg (fun v : effects R => v.val) (congrFun h q))⟩
  rw [he,record_zero_iff]
  change -g.val.2.2 ∈ _ ↔ _
  exact Submodule.neg_mem_iff _

theorem triple_surjective (hx : ∀ i, X i ≠ 0) :
    Function.Surjective (tripleRecord X R hx) := by
  intro f
  choose p hp using fun q => (f q).property.1.1
  choose u hu using fun q => (f q).property.1.2
  choose s hs using fun q => (f q).property.2
  have hproj (q : ColumnClass X) : ∃ d : V →ₗ[ℂ] V, ∀ i,
      d (X i) = (if columnClass X i = q then (1 : ℂ) else 0) • X i :=
    lineAlgebra_indicator X q
  choose d hd using hproj
  let g : G := (LinearMap.pi (fun i => (p (columnClass X i)).comp (LinearMap.proj i)),
    LinearMap.pi (fun i => (u (columnClass X i)).comp (LinearMap.proj i)),
    ∑ q, TensorProduct.map (d q) (s q))
  have hg (i : I) (c : C) : g.2.2 (X i ⊗ₜ[ℂ] c) =
      X i ⊗ₜ[ℂ] (s (columnClass X i) c) := by
    simp [g,LinearMap.sum_apply,hd,ite_smul,TensorProduct.ite_tmul]
  have hj : g ∈ J := by
    rw [triple_ker]
    constructor
    · apply LinearMap.ext; intro a; apply LinearMap.ext; intro b
      change mixed X R (g.1 a) b = g.2.2 (mixed X R a b)
      rw [mixed_apply,mixed_apply,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hg]
      exact congrArg (TensorProduct.mk ℂ V C (X i)) (LinearMap.congr_fun
        (LinearMap.congr_fun ((hp _).trans (hs (columnClass X i)).symm) (a i)) (b i))
    · apply LinearMap.ext; intro a; apply LinearMap.ext; intro b
      change mixed X R a (g.2.1 b) = g.2.2 (mixed X R a b)
      rw [mixed_apply,mixed_apply,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hg]
      exact congrArg (TensorProduct.mk ℂ V C (X i)) (LinearMap.congr_fun
        (LinearMap.congr_fun ((hu _).trans (hs (columnClass X i)).symm) (a i)) (b i))
  refine ⟨⟨g,hj⟩,?_⟩
  funext q
  apply Subtype.ext
  change Stab.diag R q.out (project (mixed X R) ⟨g,hj⟩).val = (f q).val
  rw [projected_input,← hp q]
  congr 1
  ext a
  simp [entry,g,columnClass_out]

def tripleEquiv (hx : ∀ i, X i ≠ 0) :
    ker (tripleRecord X R hx) ≃ₗ[ℂ] (ker (L (mixed X R)) × ker (M (mixed X R))) ×
      ker (N (mixed X R)) where
  toFun w := by
    have hz := (triple_zero_iff X R hx _).mp (mem_ker.mp w.property)
    have ht := (triple_ker _ _).mp w.val.property
    exact ((⟨w.val.val.1,mem_ker.mpr (ht.1.trans (mem_ker.mp hz))⟩,
      ⟨w.val.val.2.1,mem_ker.mpr (ht.2.trans (mem_ker.mp hz))⟩),⟨w.val.val.2.2,hz⟩)
  invFun w := by
    let v : G := (w.1.1.val,w.1.2.val,w.2.val)
    have ht : v ∈ J := (triple_ker _ _).mpr
      ⟨(mem_ker.mp w.1.1.property).trans (mem_ker.mp w.2.property).symm,
       (mem_ker.mp w.1.2.property).trans (mem_ker.mp w.2.property).symm⟩
    exact ⟨⟨v,ht⟩,mem_ker.mpr ((triple_zero_iff X R hx _).mpr w.2.property)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
  [FiniteDimensional ℂ C]

omit [DecidableEq I] in
theorem triple_dimension (hx : ∀ i, X i ≠ 0) :
    finrank ℂ (ker (triple (mixed X R))) =
      Fintype.card I ^ 2 * delta R + outputCount X R + z R * finrank ℂ (lineAlgebra X) := by
  have hd := LinearMap.finrank_range_add_finrank_ker (K := ℂ)
    (V := ker (triple (mixed X R))) (V₂ := ColumnClass X → common R) (tripleRecord X R hx)
  rw [← hd,
    range_eq_top.mpr (triple_surjective X R hx),finrank_top,
    Stab.function_dimension (ColumnClass X) (common R), ← lineAlgebra_finrank X,
    (tripleEquiv X R hx).finrank_eq,
    product_dimension (ker (L (mixed X R)) × ker (M (mixed X R))) (ker (N (mixed X R))),
    product_dimension (ker (L (mixed X R))) (ker (M (mixed X R))),input_freedom,delta_mixed X R hx,output_freedom,mixed_output_rank,
    Module.finrank_tensorProduct,outputCount,z]
  ring

end ATG.Cancellation.Multi

/-! Kernel dimensions are monotone in a degeneration with full local mixing. -/

namespace ATG.Cancellation.Multi

open Module LinearMap

variable {A B C : Type}
  [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
  [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
  {R S : A →ₗ[ℂ] B →ₗ[ℂ] C}

local notation "E" => A →ₗ[ℂ] B →ₗ[ℂ] C

def transport (p : A ≃ₗ[ℂ] A) (q : B ≃ₗ[ℂ] B) (f : C ≃ₗ[ℂ] C) : End ℂ (E) where
  toFun x := ((x.comp p.symm.toLinearMap).compl₂ q.symm.toLinearMap).compr₂ f.toLinearMap
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

omit [FiniteDimensional ℂ C] in
theorem diff_rank (he : LocalEquiv R S) :
    finrank ℂ (range (diff S)) ≤ finrank ℂ (range (diff R)) := by
  obtain ⟨p,q,f,hf⟩ := he
  apply le_trans _ (Submodule.finrank_map_le (transport p q f) _)
  apply Submodule.finrank_mono
  rintro _ ⟨g,rfl⟩
  let t := (p.symm.conj g.1,q.symm.conj g.2)
  refine ⟨diff R t,⟨t,rfl⟩,?_⟩
  ext a b
  change f (diff R t (p.symm a) (q.symm b)) = _
  rw [diff_apply,diff_apply,map_sub,hf,hf]
  simp [t]

theorem triple_rank (he : LocalEquiv R S) :
    finrank ℂ (range (triple S)) ≤ finrank ℂ (range (triple R)) := by
  obtain ⟨p,q,f,hf⟩ := he
  let u := transport p q f
  apply le_trans _ (Submodule.finrank_map_le (u.prodMap u) _)
  apply Submodule.finrank_mono
  rintro _ ⟨g,rfl⟩
  let t := (p.symm.conj g.1,q.symm.conj g.2.1,f.symm.conj g.2.2)
  refine ⟨triple R t,⟨t,rfl⟩,?_⟩
  apply Prod.ext
  · ext a b
    change f ((triple R t).1 (p.symm a) (q.symm b)) = _
    rw [(triple_apply _ _ _ _).1,(triple_apply _ _ _ _).1,map_sub,hf]
    simp [t,hf]
  · ext a b
    change f ((triple R t).2 (p.symm a) (q.symm b)) = _
    rw [(triple_apply _ _ _ _).2,(triple_apply _ _ _ _).2,map_sub,hf]
    simp [t,hf]

theorem diff_le (d : Degenerates R S) :
    finrank ℂ (ker (diff R)) ≤ finrank ℂ (ker (diff S)) := by
  obtain ⟨U,hu,ht⟩ := d.equiv_sequence
  have hr : finrank ℂ (range (diff S)) ≤ finrank ℂ (range (diff R)) := by
    refine finrank_range_limit_le (fun n => diff (U n)) (diff S) ?_ _ (fun n => diff_rank (hu n))
    intro x l
    let F : End ℂ (E) :=
      { toFun T := diff T x
        map_add' := by intros; ext; simp [diff_apply]; abel
        map_smul' := by intros; ext; simp [diff_apply,smul_sub] }
    exact ht (l.comp F)
  have h1 := (diff R).finrank_range_add_finrank_ker
  have h2 := (diff S).finrank_range_add_finrank_ker
  omega

theorem triple_le (d : Degenerates R S) :
    finrank ℂ (ker (triple R)) ≤ finrank ℂ (ker (triple S)) := by
  obtain ⟨U,hu,ht⟩ := d.equiv_sequence
  have hr : finrank ℂ (range (triple S)) ≤ finrank ℂ (range (triple R)) := by
    refine finrank_range_limit_le (fun n => triple (U n)) (triple S) ?_ _
      (fun n => triple_rank (hu n))
    intro x l
    let F : (E) →ₗ[ℂ] (E) × (E) :=
      { toFun T := triple T x
        map_add' := by intros; ext <;> simp [triple,L,M,N] <;> abel
        map_smul' := by intros; ext <;> simp [triple,L,M,N,smul_sub] }
    exact ht (l.comp F)
  have h1 := (triple R).finrank_range_add_finrank_ker
  have h2 := (triple S).finrank_range_add_finrank_ker
  omega

theorem three_le (d : Degenerates R S) :
    finrank ℂ (ker (diff R)) ≤ finrank ℂ (ker (diff S)) ∧
    finrank ℂ (ker (triple R)) ≤ finrank ℂ (ker (triple S)) ∧
    finrank ℂ (ker (tangent R)) ≤ finrank ℂ (ker (tangent S)) := by
  refine ⟨diff_le d,triple_le d,?_⟩
  have hr := d.tangent_rank_le
  have h1 := (tangent R).finrank_range_add_finrank_ker
  have h2 := (tangent S).finrank_range_add_finrank_ker
  omega

theorem three_eq (e : LocalEquiv R S) :
    finrank ℂ (ker (diff R)) = finrank ℂ (ker (diff S)) ∧
    finrank ℂ (ker (triple R)) = finrank ℂ (ker (triple S)) ∧
    finrank ℂ (ker (tangent R)) = finrank ℂ (ker (tangent S)) := by
  have ei : LocalEquiv S R := by
    obtain ⟨p,q,f,hf⟩ := e
    refine ⟨p.symm,q.symm,f.symm,fun a b => ?_⟩
    apply f.injective
    simp [hf]
  obtain ⟨a,b,c⟩ := three_le e.degenerates
  obtain ⟨a',b',c'⟩ := three_le ei.degenerates
  exact ⟨le_antisymm a a',le_antisymm b b',le_antisymm c c'⟩

end ATG.Cancellation.Multi

/-! Parallel-pair counts and simplicity, including the empty list. -/

namespace ATG.Cancellation.Multi

open Module LinearMap
open scoped Classical

variable {I V A B C : Type} [Fintype I]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
  (X : I → V) {R : A →ₗ[ℂ] B →ₗ[ℂ] C}

def pairs : Finset (I × I) := Finset.univ.filter fun t => ∃ c : ℂ, X t.1 = c • X t.2

theorem diag_subset : (Finset.univ : Finset I).diag ⊆ pairs X := by
  intro t ht
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,1,?_⟩
  rw [one_smul,(Finset.mem_diag.mp ht).2]

theorem count_ge : Fintype.card I ≤ count X :=
  (Finset.diag_card Finset.univ).symm.le.trans (Finset.card_le_card (diag_subset X))

theorem simple_iff (hx : ∀ i, X i ≠ 0) : Simple X ↔ count X ≤ Fintype.card I := by
  constructor
  · intro h
    change (pairs X).card ≤ _
    rw [← Finset.card_univ,← Finset.diag_card (Finset.univ : Finset I)]
    apply Finset.card_le_card
    rintro ⟨i,j⟩ ht
    obtain ⟨_,c,hc⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_diag.mpr ⟨Finset.mem_univ _,Classical.byContradiction fun hij => h.2 i j hij c hc⟩
  · intro h
    have he := Finset.eq_of_subset_of_card_le (diag_subset X)
      (by rw [Finset.diag_card]; exact h)
    refine ⟨hx,fun i j hij c hc => hij ?_⟩
    have hm : (i,j) ∈ pairs X := Finset.mem_filter.mpr ⟨Finset.mem_univ _,c,hc⟩
    rw [← he] at hm
    exact (Finset.mem_diag.mp hm).2

theorem pair_iff (hx : ∀ i, X i ≠ 0) (t : I × I) :
    t ∈ pairs X ↔ Submodule.span ℂ {X t.1} = Submodule.span ℂ {X t.2} := by
  rw [eq_comm,Submodule.span_singleton_eq_span_singleton]
  constructor
  · intro ht
    obtain ⟨_,c,hc⟩ := Finset.mem_filter.mp ht
    have h : c ≠ 0 := fun hh => hx _ (by rw [hc,hh,zero_smul])
    exact ⟨Units.mk0 c h,hc.symm⟩
  · rintro ⟨u,hu⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,u.val,hu.symm⟩

theorem direction_count (hx : ∀ i, X i ≠ 0) (D : Submodule ℂ V) :
    ((pairs X).filter fun t => Submodule.span ℂ {X t.1} = D).card =
      ((Finset.univ.filter fun i => Submodule.span ℂ {X i} = D).card) ^ 2 := by
  let F := Finset.univ.filter fun i => Submodule.span ℂ {X i} = D
  have he : (pairs X).filter (fun t => Submodule.span ℂ {X t.1} = D) = F ×ˢ F := by
    ext t
    simp only [Finset.mem_filter,pair_iff X hx,Finset.mem_product,F,Finset.mem_univ,true_and]
    exact ⟨fun ⟨a,b⟩ => ⟨b,a.symm.trans b⟩,fun ⟨a,b⟩ => ⟨a.trans b.symm,a⟩⟩
  rw [he,Finset.card_product,pow_two]

theorem count_eq_sum (hx : ∀ i, X i ≠ 0) :
    count X = ∑ D ∈ Finset.univ.image (fun i => Submodule.span ℂ {X i}),
      ((Finset.univ.filter fun i => Submodule.span ℂ {X i} = D).card) ^ 2 := by
  have hm : (pairs X : Set (I × I)).MapsTo (fun t => Submodule.span ℂ {X t.1})
      (Finset.univ.image fun i => Submodule.span ℂ {X i}) :=
    fun t _ => Finset.mem_image_of_mem _ (Finset.mem_univ t.1)
  exact (Finset.card_eq_sum_card_fiberwise hm).trans
    (Finset.sum_congr rfl fun D _ => direction_count X hx D)

variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] [FiniteDimensional ℂ C]

theorem coeff_pos (hr : R ≠ 0) : 0 < h R ∧ 0 < z R ∧ 0 < finrank ℂ (effects R) := by
  have h1 : R ∈ (range (L R) ⊓ range (M R) : Submodule ℂ _) :=
    ⟨⟨LinearMap.id,rfl⟩,⟨LinearMap.id,rfl⟩⟩
  have h2 : R ∈ common R := ⟨h1,LinearMap.id,rfl⟩
  have hp (U : Submodule ℂ (A →ₗ[ℂ] B →ₗ[ℂ] C)) (hu : R ∈ U) : 0 < finrank ℂ U := by
    apply (Module.finrank_pos_iff (R := ℂ) (M := U)).mpr
    rw [Submodule.nontrivial_iff_ne_bot]
    intro h
    rw [h,Submodule.mem_bot] at hu
    exact hr hu
  exact ⟨hp _ h1,hp _ h2,effects_pos hr⟩

end ATG.Cancellation.Multi

/-! At fixed column rank, multiplicities and component counts control orbit dimension. -/

namespace ATG.Cancellation.Multi

open Module LinearMap

variable {I V A B C : Type} [Fintype I]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
  [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
  {X Y : I → V} {R : A →ₗ[ℂ] B →ₗ[ℂ] C}

local notation "D" => Degenerates (mixed X R) (mixed Y R)
local notation "rX" => finrank ℂ (Submodule.span ℂ (Set.range X))
local notation "rY" => finrank ℂ (Submodule.span ℂ (Set.range Y))
local notation "bX" => finrank ℂ (lineAlgebra X)
local notation "bY" => finrank ℂ (lineAlgebra Y)
local notation "ρX" => finrank ℂ (range (tangent (mixed X R)))
local notation "ρY" => finrank ℂ (range (tangent (mixed Y R)))

theorem count_le (hx : ∀ i, X i ≠ 0) (hy : ∀ i, Y i ≠ 0) (hr : R ≠ 0) (d : D) :
    count X ≤ count Y := by
  have hd := diff_le d
  rw [diff_dimension X R hx,diff_dimension Y R hy] at hd
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left hd) (coeff_pos hr).1

theorem source_simple (hx : ∀ i, X i ≠ 0) (hy : Simple Y) (hr : R ≠ 0) (d : D) :
    Simple X :=
  (simple_iff X hx).mpr ((count_le hx hy.1 hr d).trans ((simple_iff Y hy.1).mp hy))

theorem components_le (hx : ∀ i, X i ≠ 0) (hy : ∀ i, Y i ≠ 0) (hr : R ≠ 0)
    (he : rX = rY) (d : D) : bX ≤ bY := by
  have hd := triple_le d
  rw [triple_dimension X R hx,triple_dimension Y R hy,outputCount,outputCount,he] at hd
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left hd) (coeff_pos hr).2.1

theorem balance (hx : ∀ i, X i ≠ 0) (hy : ∀ i, Y i ≠ 0)
    (he : rX = rY) :
    ρX + h R * count X + finrank ℂ (effects R) * bX =
    ρY + h R * count Y + finrank ℂ (effects R) * bY := by
  have ht := LinearMap.finrank_range_add_finrank_ker (K := ℂ) (tangent (mixed X R))
  have hu := LinearMap.finrank_range_add_finrank_ker (K := ℂ) (tangent (mixed Y R))
  rw [tangent_dimension X R hx,outputCount,he] at ht
  rw [tangent_dimension Y R hy,outputCount] at hu
  omega

theorem drop (hx : ∀ i, X i ≠ 0) (hy : ∀ i, Y i ≠ 0) (hr : R ≠ 0)
    (he : rX = rY) (d : D) :
    ρX = ρY + h R * (count Y - count X) + finrank ℂ (effects R) * (bY - bX) := by
  have hp := Nat.mul_le_mul_left (h R) (count_le hx hy hr d)
  have hb := Nat.mul_le_mul_left (finrank ℂ (effects R)) (components_le hx hy hr he d)
  have ht := balance (R := R) hx hy he
  rw [Nat.mul_sub,Nat.mul_sub]
  omega

theorem local_of_counts (hx : ∀ i, X i ≠ 0) (hy : ∀ i, Y i ≠ 0) (he : rX = rY)
    (hp : count X = count Y) (hb : bX = bY) (d : D) :
    LocalEquiv (mixed X R) (mixed Y R) := by
  apply d.localEquiv_of_rank
  have ht := balance (R := R) hx hy he
  rw [hp,hb] at ht
  exact Nat.add_right_cancel (Nat.add_right_cancel ht)

theorem proper (hx : ∀ i, X i ≠ 0) (hy : ∀ i, Y i ≠ 0) (hr : R ≠ 0)
    (he : rX = rY) (d : D) (hne : ¬ LocalEquiv (mixed X R) (mixed Y R)) :
    count X < count Y ∨ bX < bY := by
  rcases (count_le hx hy hr d).eq_or_lt with hp | hp
  · exact Or.inr (lt_of_le_of_ne (components_le hx hy hr he d) fun hb =>
      hne (local_of_counts hx hy he hp hb d))
  · exact Or.inl hp

theorem target_simple_local (hx : ∀ i, X i ≠ 0) (hy : Simple Y) (hr : R ≠ 0)
    (he : rX = rY) (hb : bY ≤ bX) (d : D) : LocalEquiv (mixed X R) (mixed Y R) := by
  have hp := le_antisymm (count_le hx hy.1 hr d)
    (((simple_iff Y hy.1).mp hy).trans (count_ge X))
  exact local_of_counts hx hy.1 he hp (le_antisymm (components_le hx hy.1 hr he d) hb) d

theorem simple_spanning (hx : ∀ i, X i ≠ 0) (hy : Simple Y) (hr : R ≠ 0)
    (hs : Submodule.span ℂ (Set.range Y) = ⊤) (hb : bY ≤ bX ∨ bY ≤ 1) :
    D ↔ ProjectiveEquiv X Y := by
  refine ⟨fun d => ?_,fun e => (mixed_of_projective e R).degenerates⟩
  have hh := source_simple hx hy hr d
  rcases hb with hb | hb
  · exact (degeneration_iff_of_component_le hh hy hs hb hr).mp d
  · exact (degeneration_iff_of_connected hh hy hs hb hr).mp d

end ATG.Cancellation.Multi
