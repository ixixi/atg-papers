module

public import ATG.E.Words

/-! Aligning two arbitrary projective frames over the ground field. -/

@[expose] public section

namespace ATG.Projective
open Matrix
noncomputable section

variable {K : Type*} [Field K] {x y : Fin 4 → Plane K}

def coordinates (a b : Plane K) : Plane K →ₗ[K] Plane K where
  toFun v k := if k then bracket a v / bracket a b else bracket v b / bracket a b
  map_add' v w := by
    funext k
    cases k <;> simp [bracket] <;> ring
  map_smul' r v := by
    funext k
    cases k <;> simp [bracket] <;> ring

def frame (hx : Configuration x) : Plane K ≃ₗ[K] Plane K := by
  let F := coordinates (x 0) (x 1)
  have he (v : Plane K) : F v false • x 0 + F v true • x 1 = v :=
    resolve_pair (config_bracket hx 0 1 (by decide)) v
  have hi : Function.Injective F := by
    intro u v hu
    exact (he u).symm.trans (by rw [hu, he])
  exact LinearEquiv.ofBijective F ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

theorem frame_zero (hx : Configuration x) (k : Bool) :
    frame hx (x 0) k = if k then 0 else 1 := by
  change coordinates (x 0) (x 1) _ _ = _
  have h : bracket (x 0) (x 0) = 0 := by simp [bracket,mul_comm]
  cases k <;> simp [coordinates,h,config_bracket hx 0 1 (by decide)]

theorem frame_one (hx : Configuration x) (k : Bool) :
    frame hx (x 1) k = if k then 1 else 0 := by
  change coordinates (x 0) (x 1) _ _ = _
  have h : bracket (x 1) (x 1) = 0 := by simp [bracket,mul_comm]
  cases k <;> simp [coordinates,h,config_bracket hx 0 1 (by decide)]

theorem frame_ne (hx : Configuration x) (a : Fin 4) (ha : 2 ≤ a) (k : Bool) :
    frame hx (x a) k ≠ 0 := by
  change coordinates (x 0) (x 1) _ _ ≠ 0
  cases k
  · exact div_ne_zero (config_bracket hx a 1 (by omega)) (config_bracket hx 0 1 (by decide))
  · exact div_ne_zero (config_bracket hx 0 a (by omega)) (config_bracket hx 0 1 (by decide))

def stretch (v : Plane K) (hv : ∀ k, v k ≠ 0) : Plane K ≃ₗ[K] Plane K where
  toFun u k := v k * u k
  invFun u k := u k / v k
  left_inv u := by funext k; exact mul_div_cancel_left₀ _ (hv k)
  right_inv u := by funext k; exact (mul_comm _ _).trans (div_mul_cancel₀ _ (hv k))
  map_add' u w := by funext k; exact mul_add ..
  map_smul' a u := by funext k; exact mul_left_comm ..

def last (i : Bool) : Fin 4 := if i then 2 else 3

theorem last_ge (i : Bool) : 2 ≤ last i := by cases i <;> decide

def align (hx : Configuration x) (hy : Configuration y) (i : Bool) : Plane K ≃ₗ[K] Plane K :=
  (frame hx).trans ((stretch (fun k => frame hy (y (last i)) k / frame hx (x 2) k)
    (fun k => div_ne_zero (frame_ne hy _ (last_ge i) k) (frame_ne hx _ (by decide) k))).trans
    (frame hy).symm)

theorem align_coord (hx : Configuration x) (hy : Configuration y)
    (i : Bool) (u : Plane K) (k : Bool) :
    frame hy (align hx hy i u) k =
      frame hy (y (last i)) k / frame hx (x 2) k * frame hx u k := by
  simp only [align, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

theorem align_zero (hx : Configuration x) (hy : Configuration y) (i : Bool) :
    ∃ c : K, y 0 = c • align hx hy i (x 0) := by
  refine ⟨frame hx (x 2) false / frame hy (y (last i)) false, ?_⟩
  apply (frame hy).injective
  rw [map_smul]
  funext k
  cases k <;> simp [frame_zero,align_coord]
  field_simp [frame_ne hx 2 (by decide) false,frame_ne hy _ (last_ge i) false]

theorem align_one (hx : Configuration x) (hy : Configuration y) (i : Bool) :
    ∃ c : K, y 1 = c • align hx hy i (x 1) := by
  refine ⟨frame hx (x 2) true / frame hy (y (last i)) true, ?_⟩
  apply (frame hy).injective
  rw [map_smul]
  funext k
  cases k <;> simp [frame_one,align_coord]
  field_simp [frame_ne hx 2 (by decide) true,frame_ne hy _ (last_ge i) true]

theorem align_two (hx : Configuration x) (hy : Configuration y) (i : Bool) :
    align hx hy i (x 2) = y (last i) := by
  apply (frame hy).injective
  funext k
  rw [align_coord, div_mul_cancel₀ _ (frame_ne hx 2 (by decide) k)]

def fourthMap (hx : Configuration x) (hy : Configuration y) : Plane K ≃ₗ[K] Plane K :=
  (frame hy).trans ((stretch (fun k => frame hx (x 3) k / frame hx (x 2) k)
    (fun k => div_ne_zero (frame_ne hx 3 (by decide) k) (frame_ne hx 2 (by decide) k))).trans
    (frame hy).symm)

theorem align_three (hx : Configuration x) (hy : Configuration y) (i : Bool) :
    align hx hy i (x 3) = fourthMap hx hy (y (last i)) := by
  apply (frame hy).injective
  funext k
  simp only [align_coord, fourthMap, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  change _ = frame hx (x 3) k / frame hx (x 2) k * frame hy (y (last i)) k
  ring

theorem align_outside (hx : Configuration x) (hy : Configuration y) (hne : ¬ Equivalent x y)
    (i : Bool) (b : Fin 4) : bracket (align hx hy i (x 3)) (y b) ≠ 0 := by
  obtain ⟨a,ha⟩ := exists_outside hx hy hne (align hx hy i)
  have hb (k) (c : K) (h : y k = c • align hx hy i (x a)) : False := by
    apply ha k
    rw [h]
    simp only [Pi.smul_apply,smul_eq_mul,← mul_left_comm c,← Finset.mul_sum,perp_self,mul_zero]
  have he : a = 3 := by
    fin_cases a
    · obtain ⟨c,hc⟩ := align_zero hx hy i
      exact (hb 0 c hc).elim
    · obtain ⟨c,hc⟩ := align_one hx hy i
      exact (hb 1 c hc).elim
    · exact (hb (last i) 1 (by simp [align_two])).elim
    · rfl
  subst a
  simpa [bracket,perp,sub_eq_add_neg] using ha b

theorem fourth_distinct (hx : Configuration x) (hy : Configuration y) :
    bracket (align hx hy true (x 3)) (align hx hy false (x 3)) ≠ 0 := by
  rw [align_three,align_three]
  intro h
  let g := fourthMap hx hy
  have hn : g (y 3) ≠ 0 := fun hz => hy.1 3 (g.injective (hz.trans (map_zero g).symm))
  obtain ⟨c,hc⟩ := perp_zero (x := g (y 2)) hn
    (by simpa [bracket,perp,sub_eq_add_neg,g,last] using h)
  exact (by decide : (2 : Fin 4) ≠ 3) (hy.2 2 3 c
    (g.injective (hc.trans (map_smul g c _).symm)))

def alphabet (hx : Configuration x) (hy : Configuration y) : Letter → Plane K :=
  ![y 0, y 1, y 2, y 3, align hx hy true (x 3), align hx hy false (x 3)]

theorem alphabet_six (hx : Configuration x) (hy : Configuration y) (hne : ¬ Equivalent x y) :
    Six (alphabet hx hy) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp [alphabet] at hab ⊢ <;>
    first
    | exact config_bracket hy _ _ (by decide)
    | exact align_outside hx hy hne _ _
    | exact bracket_ne (align_outside hx hy hne _ _)
    | exact fourth_distinct hx hy
    | exact bracket_ne (fourth_distinct hx hy)

theorem three_exact (hx : Configuration x) (hy : Configuration y) (hne : ¬ Equivalent x y) :
    ∃ (g : Bool → Plane K ≃ₗ[K] Plane K) (A B : Bool → Matrix (Word 3 4) (Word 3 4) K),
      diagonal (grid (fun _ : Fin 3 => y)) =
        ∑ i, image (grid (fun _ => g i ∘ x)) (A i) (B i) := by
  refine ⟨align hx hy, six_exact (alphabet_six hx hy hne) x y (align hx hy) ?_ ?_⟩
  · intro i a
    fin_cases a
    · cases i <;> exact align_zero hx hy _
    · cases i <;> exact align_one hx hy _
    · refine ⟨1,?_⟩
      rw [one_smul]
      cases i
      · exact (align_two hx hy false).symm
      · exact (align_two hx hy true).symm
    · refine ⟨1,?_⟩
      rw [one_smul]
      cases i <;> rfl
  · intro a
    fin_cases a <;> rfl

end
end ATG.Projective
