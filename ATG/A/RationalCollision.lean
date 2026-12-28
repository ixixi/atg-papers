module

public import ATG.A.BlockLists
public import ATG.A.ProbeData
public import ATG.A.ProbePolynomial

/-! The two signs of an integer polynomial give actual rational lists.
The equalities extend to either endpoint if selected as a probe. -/

@[expose] public section
noncomputable section
namespace ATG.A
open Finset

theorem realize_levels {ι : Type} [Fintype ι] [DecidableEq ι]
    (m r : ι → ℕ) (t : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hm : ∀ i, r i ≤ m i) (ht : ∀ i, (r i:ℝ) / m i = t i) :
    ∃ (W : Matrix (Labels r) (Labels m) ℚ) (p : Finset (Labels m) → ℝ),
      OptimalMix (W.map (Rat.castHom ℂ)) (1/2) p ∧
      (∀ j, 0 < loadAt p j) ∧ positiveLevels p = univ.image t ∧
      ∀ s, probe p s = ∑ i, (m i:ℝ) * t i ^ s := by
  obtain ⟨W,p,hp,h⟩ := realize_blocks m r hm
  have h' (i) (j) := (h i j).trans (ht i)
  have hpos (j : Labels m) : 0 < loadAt p j := by
    rw [h j.1 j.2]
    exact div_pos (by exact_mod_cast hr _) (by exact_mod_cast (hr _).trans_le (hm _))
  refine ⟨W,p,hp,hpos,?_,?_⟩
  · ext u
    constructor
    · intro hu
      obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp (mem_filter.mp hu).1
      exact mem_image.mpr ⟨i,mem_univ _,(h' i j).symm⟩
    intro hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    let j : Fin (m i) := ⟨0,(hr i).trans_le (hm i)⟩
    exact mem_filter.mpr ⟨mem_image.mpr ⟨⟨i,j⟩,mem_univ _,h' i j⟩,
      (hpos ⟨i,j⟩).trans_eq (h' i j)⟩
  intro s
  unfold probe
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  simp only [hpos,↓reduceIte]
  simp only [h',sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem geometric_blocks {k D : ℕ} {a : ℕ → ℕ} (hk : 0 < k) (hD : 0 < D)
    (ha : ∀ i, i < 2*k → 0 < a i) (e : ℕ) (he : e ≤ 1) :
    ∃ (m r : Fin k → ℕ) (W : Matrix (Labels r) (Labels m) ℚ)
      (p : Finset (Labels m) → ℝ),
      OptimalMix (W.map (Rat.castHom ℂ)) (1/2) p ∧
      (∀ j, 0 < loadAt p j) ∧ (positiveLevels p).card = k ∧
      (1 ∈ positiveLevels p ↔ e = 0) ∧
      ∀ s : ℝ, probe p s = (2:ℝ)^(D*(2*k-1)) *
        ∑ j : Fin k, (a (2*j.val+e):ℝ) * (((2:ℝ)^D)⁻¹ ^ s)^(2*j.val+e) := by
  let n (j : Fin k) := 2*j.val+e
  let N := D*(2*k-1)
  let m (j : Fin k) := a (n j) * 2^N
  let r (j : Fin k) := a (n j) * 2^(N-D*n j)
  let t (j : Fin k) := ((2:ℝ)^(D*n j))⁻¹
  have hx (j) : n j < 2*k := by unfold n; omega
  have hN (j) : D*n j ≤ N := Nat.mul_le_mul_left _ (by have := hx j; omega)
  have hr (j) : 0 < r j := Nat.mul_pos (ha _ (hx j)) (by positivity)
  have hm (j) : r j ≤ m j :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have ht (j) : (r j:ℝ) / m j = t j := by
    unfold r m t
    push_cast
    have hp : 0 < (a (n j):ℝ) := by exact_mod_cast ha _ (hx j)
    rw [pow_sub₀ _ (by norm_num) (hN j)]
    field_simp
  have hi : Function.Injective (fun x : ℕ => ((2:ℝ)^(D*x))⁻¹) := by
    intro x y h
    exact Nat.eq_of_mul_eq_mul_left hD
      ((pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective (inv_inj.mp h))
  have hin : Function.Injective t := by
    intro i j h
    have hx := hi (show ((2:ℝ)^(D*n i))⁻¹ = ((2:ℝ)^(D*n j))⁻¹ from h)
    unfold n at hx
    omega
  obtain ⟨W,p,hp,hpos,hl,hv⟩ := realize_levels m r t hr hm ht
  refine ⟨m,r,W,p,hp,hpos,?_,?_,?_⟩
  · rw [hl,card_image_of_injective _ hin,card_univ,Fintype.card_fin]
  · rw [hl,mem_image]
    constructor
    · rintro ⟨i,_,hi'⟩
      have h : n i = 0 := hi (by simpa [t] using hi')
      unfold n at h
      omega
    intro h
    exact ⟨⟨0,hk⟩,mem_univ _,by simp [t,n,h]⟩
  intro s
  rw [hv,mul_sum]
  apply sum_congr rfl
  intro i _
  change (m i:ℝ) * (t i)^s = (2:ℝ)^N * ((a (n i):ℝ) * (((2:ℝ)^D)⁻¹ ^ s)^(n i))
  have heq : (t i)^s = (((2:ℝ)^D)⁻¹ ^ s)^(n i) := by
    unfold t
    rw [pow_mul,← inv_pow,← Real.rpow_natCast_mul (by positivity),
      ← Real.rpow_mul_natCast (by positivity),mul_comm]
  rw [heq]
  unfold m
  push_cast
  ring

theorem rational_collision (B : Finset ℚ) (hB : ∀ s ∈ B, 0 ≤ s)
    {k : ℕ} (hk : B.card < 2*k) :
    ∃ (m r n u : Fin k → ℕ) (Z : Matrix (Labels r) (Labels m) ℚ)
      (Y : Matrix (Labels u) (Labels n) ℚ)
      (p : Finset (Labels m) → ℝ) (q : Finset (Labels n) → ℝ),
      OptimalMix (Z.map (Rat.castHom ℂ)) (1/2) p ∧
      OptimalMix (Y.map (Rat.castHom ℂ)) (1/2) q ∧
      (∀ j, 0 < loadAt p j) ∧ (∀ j, 0 < loadAt q j) ∧
      (positiveLevels p).card = k ∧ (positiveLevels q).card = k ∧
      1 ∈ positiveLevels p ∧ 1 ∉ positiveLevels q ∧
      ∀ s ∈ B, probe p (s:ℝ) = probe q (s:ℝ) := by
  obtain ⟨D,a,hD,ha,hz⟩ := prescribed_polynomial B hB hk
  have h : 0 < k := by omega
  obtain ⟨m,r,Z,p,hp,hp',h₁,h₂,h₃⟩ := geometric_blocks h hD ha 0 (by decide)
  obtain ⟨n,u,Y,q,hq,hq',h₄,h₅,h₆⟩ := geometric_blocks h hD ha 1 le_rfl
  refine ⟨m,r,n,u,Z,Y,p,q,hp,hq,hp',hq',h₁,h₄,h₂.mpr rfl,mt h₅.mp one_ne_zero,?_⟩
  intro s hs
  have hh := hz s hs
  rw [parity_sum (fun i => (a i:ℝ)),sub_eq_zero] at hh
  rw [h₃,h₆]
  simp only [Nat.add_zero,hh]

variable {E K E' K' : Type} [Fintype E] [DecidableEq E] [Fintype K]
    [Fintype E'] [DecidableEq E'] [Fintype K']
    {Z : Matrix K E ℂ} {Y : Matrix K' E' ℂ} {b c : ℝ}
    {p : Finset E → ℝ} {q : Finset E' → ℝ}

theorem loopless_probe (hp : OptimalMix Z b p) (hb : 0 < b) (hb' : b < 1)
    (hl : ∀ j, 0 < loadAt p j) :
    (∀ j, ∃ k, Z k j ≠ 0) ∧ probe p 0 = (Fintype.card E:ℝ) := by
  constructor
  · intro j
    by_contra! hn
    exact (hl j).ne' ((zero_load hp hb hb' j).mpr hn)
  simp [probe,hl]

theorem collision_endpoints (hp : OptimalMix Z b p) (hb : 0 < b) (hb' : b < 1)
    (hq : OptimalMix Y c q) (hc : 0 < c) (hc' : c < 1)
    (hl : ∀ j, 0 < loadAt p j) (hl' : ∀ j, 0 < loadAt q j)
    {B : Finset ℚ} (he : ∀ s ∈ B, probe p (s:ℝ) = probe q (s:ℝ)) :
    (0 ∈ B → Fintype.card E = Fintype.card E') ∧
    (1 ∈ B → colRank Z univ = colRank Y univ) := by
  constructor
  · intro h
    have hh := he 0 h
    rw [Rat.cast_zero,(loopless_probe hp hb hb' hl).2,(loopless_probe hq hc hc' hl').2] at hh
    exact_mod_cast hh
  intro h
  have hh := he 1 h
  rw [Rat.cast_one,probe_one hp hb hb',probe_one hq hc hc'] at hh
  exact_mod_cast hh

end ATG.A
