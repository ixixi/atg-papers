module

public import ATG.Cancellation.GhzRelations

/-! Lift a block presentation to arbitrary direct sums of copies. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation.GHZ

open Module Submodule

variable {I J K V : Type} [AddCommGroup V] [Module ℂ V]

variable {X Y : I → V} {b : I → J × Fin 3} {t : I → K}

def repeatBlock (b : I → J × Fin 3) (q : ℕ) (i : Fin q × I) : (Fin q × J) × Fin 3 :=
  ((i.1,(b i.2).1),(b i.2).2)

def repeatCircuit (t : I → K) (q : ℕ) (i : Fin q × I) : Fin q × K := (i.1,t i.2)

theorem count_repeatBlock (b : I → J × Fin 3) (q : ℕ) (j : Fin q × J) (a : Fin 3) :
    count (repeatBlock b q) (j,a) = count b (j.2,a) := by
  rcases j with ⟨v,j⟩
  apply Nat.card_congr
  refine ⟨fun i => ⟨i.val.2,?_⟩,fun i => ⟨(v,i.val),?_⟩,?_,?_⟩
  · have h := i.property
    simp [repeatBlock] at h
    exact Prod.ext h.1.2 h.2
  · simp [repeatBlock,i.property]
  · rintro ⟨⟨w,i⟩,hi⟩
    have e := congrArg (fun p => p.1.1) hi
    exact Subtype.ext (Prod.ext e.symm rfl)
  · exact fun _ => rfl

theorem count_repeatCircuit (t : I → K) (q : ℕ) (k : Fin q × K) :
    count (repeatCircuit t q) k = count t k.2 := by
  rcases k with ⟨u,k⟩
  apply Nat.card_congr
  refine ⟨fun i => ⟨i.val.2,congrArg Prod.snd i.property⟩,
    fun i => ⟨(u,i.val),Prod.ext rfl i.property⟩,?_,fun _ => rfl⟩
  exact fun i => Subtype.ext (Prod.ext (congrArg Prod.fst i.property).symm rfl)

variable [Fintype I]

theorem combine_copies (X : I → V) (q : ℕ) (c : Fin q × I → ℂ) (v : Fin q) :
    combine (copies q X) c v = combine X (fun i => c (v,i)) := by
  simp [combine,copies,Fintype.sum_prod_type,Finset.sum_apply,Pi.single_apply,smul_ite]

theorem span_copies (hs : span ℂ (Set.range X) = ⊤) (q : ℕ) :
    span ℂ (Set.range (copies q X)) = ⊤ := by
  apply combine_span.mpr
  intro y
  choose c hc using fun v => combine_span.mp hs (y v)
  refine ⟨fun i => c i.1 i.2,funext fun v => ?_⟩
  rw [combine_copies]
  exact hc v

theorem Blocks.repeat (h : Blocks X b) (q : ℕ) :
    Blocks (copies q X) (repeatBlock b q) := by
  intro c
  constructor
  · intro hc
    choose d hd he using fun v => (h (fun i => c (v,i))).mp
      ((combine_copies X q c v).symm.trans (congrFun hc v))
    exact ⟨fun j => d j.1 j.2,fun j => hd j.1 j.2,fun i => he i.1 i.2⟩
  · rintro ⟨d,hd,he⟩
    funext v
    rw [combine_copies]
    exact (h _).mpr ⟨fun j => d (v,j),fun j => hd (v,j),fun i => he (v,i)⟩

theorem Circuits.repeat (h : Circuits Y t) (q : ℕ) :
    Circuits (copies q Y) (repeatCircuit t q) := by
  intro c
  constructor
  · intro hc
    choose d he using fun v => (h (fun i => c (v,i))).mp
      ((combine_copies Y q c v).symm.trans (congrFun hc v))
    exact ⟨fun j => d j.1 j.2,fun i => he i.1 i.2⟩
  · rintro ⟨d,he⟩
    funext v
    rw [combine_copies]
    exact (h _).mpr ⟨fun j => d (v,j),fun i => he (v,i)⟩

end ATG.Cancellation.GHZ
