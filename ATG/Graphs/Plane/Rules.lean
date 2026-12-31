module

public import ATG.Graphs.Rules
public import ATG.A.Planar.Band

/-! Read the same evaluation in three orders. Each wire uses the distance
between its own two sites. The price need not be invariant under a symmetry
of the triangle. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.A.Network ATG.A.Network.Shape
variable {f : Evaluation}

theorem walshRules_of_ordinary (hf : Ordinary f) : WalshRules f :=
  ⟨(ordinary_rules hf).1, (ordinary_rules hf).2,
    ordinary_excess_of hf (show 0 < 64 by norm_num)⟩

/-- The first reader and the edge label share a wire. -/
theorem middle_wire (H : NetworkValue) (hs : Spectral H) :
    WireLaw (middle (triangle H left)) := by
  intro I _ _
  change triangle H left (fun (i : I) (_ : Unit) (j : I) => delta i j) = _
  cases isEmpty_or_nonempty I with
  | inl h =>
    have hr := (triangle_rules H left hs.1).1
    rw [show (fun (i : I) (_ : Unit) (j : I) => delta i j) = 0 from
      funext fun i => isEmptyElim i,zero_price hr.1 hr.2.2,
      Fintype.card_eq_zero,Nat.cast_zero,Real.zero_rpow (by norm_num)]
  | inr h =>
    let e : ((I × Unit) × I) ≃ I × I :=
      ⟨fun x => (x.1.1,x.2),fun y => ((y.1,()),y.2),fun _ => rfl,fun _ => rfl⟩
    have he : H.val (triShape left) (unpack (fun (i : I) (_ : Unit) (j : I) => delta i j)) =
        H.val (leg (top left) ⊠ₛ leg center) (wireArray I) := by
      refine H.relabel _ _ _ _ e ?_ (fun _ => rfl)
      intro p x y
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun _ => Subsingleton.elim _ _⟩,h.2⟩⟩
    have hd : length (top left) center = 1 := by
      unfold length top left center
      dsimp
      norm_num [div_pow]
    simp only [triangle,he,H.wire,hd,Real.rpow_one]

/-- The second reader and the same edge label share a wire. -/
theorem reverse_middle_wire (H : NetworkValue) (hs : Spectral H) :
    WireLaw (reverseSites (middle (triangle H left))) := by
  intro I _ _
  change triangle H left (fun (_ : Unit) (i j : I) => delta i j) = _
  cases isEmpty_or_nonempty I with
  | inl h =>
    have hr := (triangle_rules H left hs.1).1
    rw [show (fun (_ : Unit) (i j : I) => delta i j) = 0 from
      funext fun _ => funext fun i => isEmptyElim i,zero_price hr.1 hr.2.2,
      Fintype.card_eq_zero,Nat.cast_zero,Real.zero_rpow (by norm_num)]
  | inr h =>
    let e : ((Unit × I) × I) ≃ I × I :=
      ⟨fun x => (x.1.2,x.2),fun y => (((),y.1),y.2),fun _ => rfl,fun _ => rfl⟩
    have he : H.val (triShape left) (unpack (fun (_ : Unit) (i j : I) => delta i j)) =
        H.val (leg (ray left 1) ⊠ₛ leg center) (wireArray I) := by
      refine H.relabel _ _ _ _ e ?_ (fun _ => rfl)
      intro p x y
      exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun _ => Subsingleton.elim _ _,h.1⟩,h.2⟩⟩
    have hd : length (ray left 1) center = 1 := by
      unfold length ray left center
      dsimp
      norm_num [div_pow]
    simp only [triangle,he,H.wire,hd,Real.rpow_one]

theorem both_of_wires (hf : LocalRules f) (hm : Multiplicative f)
    (hu : WireLaw (middle f)) (hv : WireLaw (reverseSites (middle f))) :
    Both (middle f) := by
  refine ⟨⟨⟨?_,?_,hu⟩,?_⟩,⟨?_,?_,hv⟩,?_⟩
  · intro I J K L M N _ _ _ _ _ _ a b c X
    have he : (fun i k j => localImage a b c X i j k) =
        localImage a c b (fun x z y => X x y z) := by
      funext i k j
      simp only [localImage,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      simp only [mul_left_comm]
    change f (fun i k j => localImage a b c X i j k) ≤ _
    rw [he]
    exact hf.1 _ _ _ _
  · intro I J K L M N _ _ _ _ _ _ X Y
    have he : (fun i k j => blockSum X Y i j k) =
        blockSum (fun x z y => X x y z) (fun x z y => Y x y z) := by
      funext i k j
      cases i <;> cases k <;> cases j <;> rfl
    change f (fun i k j => blockSum X Y i j k) = _
    rw [he]
    exact hf.2.1 _ _
  · intro I J K L M N _ _ _ _ _ _ X Y
    exact hm (fun x z y => X x y z) (fun x z y => Y x y z)
  · intro I J K L M N _ _ _ _ _ _ a b c X
    have he : (fun k i j => localImage a b c X i j k) =
        localImage c a b (fun z x y => X x y z) := by
      funext k i j
      simp only [localImage,Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      simp only [mul_left_comm]
    change f (fun k i j => localImage a b c X i j k) ≤ _
    rw [he]
    exact hf.1 _ _ _ _
  · intro I J K L M N _ _ _ _ _ _ X Y
    have he : (fun k i j => blockSum X Y i j k) =
        blockSum (fun z x y => X x y z) (fun z x y => Y x y z) := by
      funext k i j
      cases i <;> cases k <;> cases j <;> rfl
    change f (fun k i j => blockSum X Y i j k) = _
    rw [he]
    exact hf.2.1 _ _
  · intro I J K L M N _ _ _ _ _ _ X Y
    exact hm (fun z x y => X x y z) (fun z x y => Y x y z)

theorem both_of_ordinary (hf : Ordinary f) : Both (middle f) := by
  obtain ⟨H,hs,he⟩ := hf
  change @f = @triangle H left at he
  subst f
  obtain ⟨hl,hm⟩ := triangle_rules H left hs.1
  exact both_of_wires hl hm (middle_wire H hs) (reverse_middle_wire H hs)

theorem system_of_ordinary (hf : Ordinary f) : System f :=
  ⟨walshRules_of_ordinary hf,both_of_ordinary hf⟩

end ATG.Graphs
