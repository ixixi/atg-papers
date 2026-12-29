module

public import ATG.Cancellation.GhzComponents
public import ATG.Cancellation.GhzRepeat
public import ATG.Cancellation.GhzNecessity
public import ATG.Cancellation.GhzSufficiency
public import ATG.Cancellation.GhzPacking
public import ATG.Cancellation.GhzDot

/-! Exact divisibility of the diagonal catalyst dimension. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation.GHZ

open Module Submodule

variable {I J K V : Type} [AddCommGroup V] [Module ℂ V]

variable [Fintype I] [FiniteDimensional ℂ V]

theorem split_iff [Fintype J] [Fintype K] {X Y : I → V} {b : I → J × Fin 3}
    {t : I → K} (hx : Blocks X b) (hy : Circuits Y t)
    (hs : span ℂ (Set.range X) = ⊤) (hs' : Simple Y)
    (hb : Function.Surjective b) (ht : Function.Surjective t)
    (hc : Fintype.card (J × Bool) = Fintype.card K) :
    Degenerates (labelled X) (labelled Y) ↔ Packing (fun j a => count b (j,a)) (count t) :=
  ⟨packing_of_deg hx hy hs' hb ht hc, deg_of_packing hx hy hs hb⟩

theorem ghz_split_iff [Fintype J] [Fintype K] {X Y : I → V} {b : I → J × Fin 3}
    {t : I → K} (hx : Blocks X b) (hy : Circuits Y t)
    (hs : span ℂ (Set.range X) = ⊤) (hs' : Simple Y)
    (hb : Function.Surjective b) (ht : Function.Surjective t)
    (hc : Fintype.card (J × Bool) = Fintype.card K) (q : ℕ) :
    Degenerates (mixed X (ghz q)) (mixed Y (ghz q)) ↔
      Packing (fun j : Fin q × J => fun a => count b (j.2,a))
        (fun k : Fin q × K => count t k.2) := by
  have hb' : Function.Surjective (repeatBlock b q) := by
    rintro ⟨⟨v,j⟩,a⟩
    obtain ⟨i,hi⟩ := hb (j,a)
    exact ⟨(v,i),by simp [repeatBlock,hi]⟩
  have ht' : Function.Surjective (repeatCircuit t q) := by
    rintro ⟨v,k⟩
    obtain ⟨i,rfl⟩ := ht k
    exact ⟨(v,i),rfl⟩
  have hc' : Fintype.card ((Fin q × J) × Bool) = Fintype.card (Fin q × K) := by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,← hc,Fintype.card_prod,
      Nat.mul_assoc]
  rw [mixed_ghz_iff,split_iff (hx.repeat q) (hy.repeat q) (span_copies hs q)
    (hs'.copies q) hb' ht' hc']
  simp only [count_repeatBlock,funext (count_repeatCircuit t q)]

/-- A fixed format on both sides. The lists are chosen before the catalyst. -/
theorem divisor {m : ℕ} (hm : 2 ≤ m) (hn : Fintype.card I = 8*m^2-2)
    (hd : finrank ℂ V = 8*m^2-4*m) :
    ∃ X Y : I → V, Simple X ∧ Simple Y ∧
      span ℂ (Set.range X) = ⊤ ∧ span ℂ (Set.range Y) = ⊤ ∧
      finrank ℂ (lineAlgebra X) = 2*m-1 ∧ finrank ℂ (lineAlgebra Y) = 4*m-2 ∧
      ¬Degenerates (labelled X) (labelled Y) ∧
      (∀ q, Degenerates (mixed X (ghz q)) (mixed Y (ghz q)) ↔ m ∣ q) ∧
      ∀ q r, 0 < r → (Degenerates (mixed X (ghzDot q r)) (mixed Y (ghzDot q r)) ↔ m ∣ q) := by
  have he : finrank ℂ V + Fintype.card (CircuitIdx m) = Fintype.card I := by
    rw [hd,card_circuits hm,hn]
    have h : 4*m ≤ 8*m^2 := by nlinarith
    omega
  obtain ⟨b,hb⟩ := partition_exists (I := I)
    (fun p : BlockIdx m × Fin 3 => parts m p.1 p.2)
    (by rw [Fintype.sum_prod_type,parts_total hm,hn])
  obtain ⟨t,ht⟩ := partition_exists (I := I) (lengths m) (hn.trans (lengths_total hm).symm)
  have hbs := count_surj (b := b) fun j => by rw [hb]; exact parts_pos hm _ _
  have hts := count_surj (b := t) fun k => by rw [ht]; exact lt_of_lt_of_le (by decide) (lengths_min hm k)
  obtain ⟨X,hs,hx⟩ := realize (blockMap b) (blockMap_injective hbs) he
  obtain ⟨Y,hs',hy⟩ := realize (pull t) (pull_injective hts) he
  have hx' : Blocks X b := by
    intro c
    rw [← LinearMap.mem_ker,hx,blockMap_range]
  have hy' : Circuits Y t := by
    intro c
    rw [← LinearMap.mem_ker,hy]
    exact ⟨fun ⟨d,h⟩ => ⟨d,fun i => congrFun h.symm i⟩,
      fun ⟨d,h⟩ => ⟨d,(funext h).symm⟩⟩
  have sx := hx'.simple (fun j a d had => by rw [hb,hb]; exact parts_pair hm j a d had)
  have sy := hy'.simple (fun k => by rw [ht]; exact lengths_min hm k)
  have hmain (q : ℕ) :
      Degenerates (mixed X (ghz q)) (mixed Y (ghz q)) ↔ m ∣ q := by
    rw [ghz_split_iff hx' hy' hs sy hbs hts rfl,←packing_iff hm]
    simp only [hb,ht]
  refine ⟨X,Y,sx,sy,hs,hs',(hx'.components hbs hs).trans (card_blocks m),
    (hy'.components hts hs').trans (card_circuits hm),?_,hmain,?_⟩
  · rw [← mixed_ghz_one_iff,hmain]
    exact fun h => (by omega : m ≠ 1) (Nat.eq_one_of_dvd_one h)
  · exact fun q _ hr => (mixed_ghzDot_iff q hr sy.1).trans (hmain q)

theorem standard_divisor {m : ℕ} (hm : 2 ≤ m) :
    ∃ X Y : Fin (8*m^2-2) → Fin (8*m^2-4*m) → ℂ, Simple X ∧ Simple Y ∧
      span ℂ (Set.range X) = ⊤ ∧ span ℂ (Set.range Y) = ⊤ ∧
      finrank ℂ (lineAlgebra X) = 2*m-1 ∧ finrank ℂ (lineAlgebra Y) = 4*m-2 ∧
      ¬Degenerates (labelled X) (labelled Y) ∧
      (∀ q, Degenerates (mixed X (ghz q)) (mixed Y (ghz q)) ↔ m ∣ q) ∧
      ∀ q r, 0 < r → (Degenerates (mixed X (ghzDot q r)) (mixed Y (ghzDot q r)) ↔ m ∣ q) :=
  divisor hm (Fintype.card_fin _) (by rw [finrank_pi,Fintype.card_fin])

omit [FiniteDimensional ℂ V] in
theorem nonmonotone {m : ℕ} (hm : 2 ≤ m) {X Y : I → V}
    (h : ∀ q, Degenerates (mixed X (ghz q)) (mixed Y (ghz q)) ↔ m ∣ q) :
    Degenerates (mixed X (ghz m)) (mixed Y (ghz m)) ∧
    ¬Degenerates (mixed X (ghz (m+1))) (mixed Y (ghz (m+1))) ∧
    Degenerates (mixed X (ghz (2*m))) (mixed Y (ghz (2*m))) := by
  rw [h,h,h]
  exact ⟨dvd_refl _,fun hd => (by omega : m ≠ 1)
    (Nat.eq_one_of_dvd_one ((Nat.dvd_add_right (dvd_refl m)).mp hd)),dvd_mul_left _ _⟩

end ATG.Cancellation.GHZ
