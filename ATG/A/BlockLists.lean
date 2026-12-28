module

public import ATG.A.Probes
public import ATG.A.Sparse
public import Mathlib.Data.Matrix.Block

/-! Direct sums of uniform rational blocks. Exchange within a summand
forces every optimal load to be constant on that summand. -/

@[expose] public section
noncomputable section
namespace ATG.A
open Finset Matrix

theorem rational_uniform (r m : ℕ) : ∃ Z : Matrix (Fin r) (Fin m) ℚ, Uniform (extend ℂ Z) := by
  let s := fun _ : Fin m => (univ : Finset (Fin r))
  have h : HallUpTo r s := by
    intro J hJ
    rcases J.eq_empty_or_nonempty with rfl|⟨j,hj⟩
    · simp
    exact hJ.trans ((show r = (s j).card by simp [s]).le.trans
      (card_le_card (subset_biUnion_of_mem s hj)))
  obtain ⟨P,S,_,_,_,hh⟩ := sparse_realization h (fun _ => Set.univ) (fun _ => Set.infinite_univ)
  exact ⟨_,(uniform_extend_iff ℂ (P*S)).mpr hh⟩

theorem read_uniform {r m : ℕ} {Z : Matrix (Fin r) (Fin m) ℂ}
    (hz : Uniform Z) (B : Finset (Fin m)) (h : B.card = r) : ∃ L, Reads Z B L := by
  let e : B ≃ Fin r := Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans h)
  let f : Fin r ↪ Fin m := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let U := Z.submatrix id f
  have hu : U⁻¹ * U = 1 := U.nonsing_inv_mul (isUnit_iff_ne_zero.mpr (hz _))
  refine ⟨Matrix.of (fun i k => if hi : i ∈ B then U⁻¹ (e ⟨i,hi⟩) k else 0),?_⟩
  intro i hi j hj
  have hh := congrArg (fun M : Matrix (Fin r) (Fin r) ℂ => M (e ⟨i,hi⟩) (e ⟨j,hj⟩)) hu
  simp only [Matrix.mul_apply,Matrix.one_apply] at hh
  simpa [Matrix.mul_apply,hi,U,f,delta] using hh

abbrev Labels {ι : Type} (m : ι → ℕ) := Σ i, Fin (m i)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r m : ι → ℕ}
    {Z : (i : ι) → Matrix (Fin (r i)) (Fin (m i)) ℂ} {B : Finset (Labels m)}

def part (B : Finset (Labels m)) (i : ι) := univ.filter fun j : Fin (m i) => (⟨i,j⟩ : Labels m) ∈ B

theorem sum_parts (B : Finset (Labels m)) : ∑ i, (part B i).card = B.card := by
  rw [← card_sigma]
  congr 1
  ext ⟨i,j⟩
  simp [part]

theorem part_bound {L : Matrix (Labels m) (Labels r) ℂ}
    (hl : Reads (blockDiagonal' Z) B L) (i : ι) : (part B i).card ≤ r i := by
  let M : Matrix (Fin (m i)) (Fin (r i)) ℂ := Matrix.of fun j k => L ⟨i,j⟩ ⟨i,k⟩
  have he : Reads (Z i) (part B i) M := by
    intro j hj k hk
    have hh := hl ⟨i,j⟩ (mem_filter.mp hj).2 ⟨i,k⟩ (mem_filter.mp hk).2
    rw [Matrix.mul_apply,Fintype.sum_sigma,sum_eq_single i] at hh
    · simpa [Matrix.mul_apply,M,delta,blockDiagonal'_apply'] using hh
    · intro a _ h
      simp [blockDiagonal'_apply_ne _ _ _ h]
    · simp
  have hx := (rank_lower univ he).trans (Matrix.rank_le_card_height _)
  simpa using hx

theorem read_parts (hz : ∀ i, Uniform (Z i)) (h : ∀ i, (part B i).card = r i) :
    ∃ L, Reads (blockDiagonal' Z) B L := by
  choose M hM using fun i => read_uniform (hz i) (part B i) (h i)
  refine ⟨blockDiagonal' M,?_⟩
  rintro ⟨i,j⟩ hj ⟨k,l⟩ hl
  rw [← blockDiagonal'_mul]
  by_cases he : i = k
  · subst k
    simpa [blockDiagonal'_apply',delta] using
      hM i j (mem_filter.mpr ⟨mem_univ _,hj⟩) l (mem_filter.mpr ⟨mem_univ _,hl⟩)
  simp [blockDiagonal'_apply',delta,he]

theorem basis_parts (hz : ∀ i, Uniform (Z i)) (hm : ∀ i, r i ≤ m i) :
    ColumnBasis (blockDiagonal' Z) B ↔ ∀ i, (part B i).card = r i := by
  constructor
  · rintro ⟨⟨L,hL⟩,hx⟩
    have h₁ (i) := part_bound hL i
    have h₂ : ∑ i, (part B i).card = ∑ i, r i := by
      refine le_antisymm (sum_le_sum fun i _ => h₁ i) ?_
      choose D hD using fun i => (show ∃ D : Finset (Fin (m i)), D.card = r i by
        obtain ⟨D,_,hh⟩ := exists_superset_card_eq (s := (∅ : Finset (Fin (m i)))) (n := r i)
          (by simp) (by simpa using hm i)
        exact ⟨D,hh⟩)
      have hd (i) : part (univ.sigma D) i = D i := by ext; simp [part]
      obtain ⟨M,hM⟩ := read_parts hz (fun i => (congrArg card (hd i)).trans (hD i))
      simpa [sum_parts,card_sigma,hD] using hx _ _ hM
    exact fun i => (sum_eq_sum_iff_of_le (fun i _ => h₁ i)).mp h₂ i (mem_univ _)
  · intro h
    refine ⟨read_parts hz h,fun D M hM => ?_⟩
    rw [← sum_parts D,← sum_parts B]
    exact sum_le_sum fun i _ => (part_bound hM i).trans_eq (h i).symm

variable {p : Finset (Labels m) → ℝ} {b : ℝ}

theorem block_exchange (hz : ∀ i, Uniform (Z i)) (hm : ∀ i, r i ≤ m i)
    (hp : OptimalMix (blockDiagonal' Z) b p) (hb : 0 < b) (hb' : b < 1)
    (i : ι) (j k : Fin (m i)) : loadAt p ⟨i,j⟩ ≤ loadAt p ⟨i,k⟩ := by
  by_contra! h
  obtain ⟨B,hB,hj,hk⟩ : ∃ B, 0 < p B ∧ (⟨i,j⟩ : Labels m) ∈ B ∧ (⟨i,k⟩ : Labels m) ∉ B := by
    by_contra! hn
    apply h.not_ge
    apply sum_le_sum
    intro D _
    rcases (hp.1.1 D).eq_or_lt with hd|hd
    · simp [← hd]
    by_cases hj : (⟨i,j⟩ : Labels m) ∈ D
    · simp [hj,hn _ hd hj]
    simp only [hj,↓reduceIte]
    exact ite_nonneg hd.le le_rfl
  apply h.not_ge
  refine optimal_exchange hp hb hb' hB hj hk ((basis_parts hz hm).mpr ?_)
  intro a
  rw [← (basis_parts hz hm).mp (hp.1.2.2 _ hB) a]
  by_cases ha : a = i
  · subst a
    have hx : j ∈ part B i := mem_filter.mpr ⟨mem_univ _,hj⟩
    have hy : k ∉ (part B i).erase j := fun h => hk (mem_filter.mp (mem_erase.mp h).2).2
    rw [show part (insert ⟨i,k⟩ (B.erase ⟨i,j⟩)) i = insert k ((part B i).erase j) by
      ext; simp [part],card_insert_of_notMem hy,card_erase_add_one hx]
  congr 1
  ext
  simp [part,ha]

theorem block_load (hz : ∀ i, Uniform (Z i)) (hm : ∀ i, r i ≤ m i)
    (hp : OptimalMix (blockDiagonal' Z) b p) (hb : 0 < b) (hb' : b < 1)
    (i : ι) (j : Fin (m i)) : loadAt p ⟨i,j⟩ = (r i:ℝ) / m i := by
  have he (k : Fin (m i)) : loadAt p ⟨i,k⟩ = loadAt p ⟨i,j⟩ :=
    le_antisymm (block_exchange hz hm hp hb hb' i k j) (block_exchange hz hm hp hb hb' i j k)
  have hs : ∑ k : Fin (m i), loadAt p ⟨i,k⟩ = (r i:ℝ) := by
    unfold loadAt
    rw [sum_comm]
    calc
      _ = ∑ D, p D * (r i:ℝ) := by
        apply sum_congr rfl
        intro D _
        rcases (hp.1.1 D).eq_or_lt with hD|hD
        · simp [← hD]
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
        exact congrArg (fun n : ℕ => p D * (n:ℝ))
          ((basis_parts hz hm).mp (hp.1.2.2 D hD) i)
      _ = _ := by rw [← sum_mul,hp.1.2.1,one_mul]
  rw [sum_eq_card_nsmul (fun k _ => he k),card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] at hs
  exact (eq_div_iff (by exact_mod_cast (Nat.zero_lt_of_lt j.isLt).ne' : (m i:ℝ) ≠ 0)).mpr hs

theorem realize_blocks (m r : ι → ℕ) (hm : ∀ i, r i ≤ m i) :
    ∃ (W : Matrix (Labels r) (Labels m) ℚ) (p : Finset (Labels m) → ℝ),
      OptimalMix (W.map (Rat.castHom ℂ)) (1/2) p ∧
      ∀ i (j : Fin (m i)), loadAt p ⟨i,j⟩ = (r i:ℝ) / m i := by
  choose Z hz using fun i => rational_uniform (r i) (m i)
  obtain ⟨p,hp⟩ := optimal_exists (blockDiagonal' fun i => extend ℂ (Z i))
    (by norm_num : (0:ℝ) < 1/2)
  refine ⟨blockDiagonal' Z,p,?_, block_load hz hm hp (by norm_num) (by norm_num)⟩
  rw [blockDiagonal'_map _ _ (map_zero _)]
  exact hp

end ATG.A
