module

public import ATG.A.Planar.Raw
public import OAI.LinearAlgebra.SpectralBooks.FinitePlacementDiameter
public import OAI.LinearAlgebra.SpectralBooks.FinitePlacementNormalization

@[expose] public section

/-! A common scaled spectral point at each set of distinct sites and the
unit wire law suffice. In particular transport and the diameter bound
are consequences of compatibility. -/

noncomputable section
open scoped Classical
namespace ATG.A.Network
open OAI.LinearAlgebra.SpectralBooks SiteTensor

/-- A finite list of sites may have repetitions. On grouping all the
legs at each point, its price must agree with the spectral point there,
also when some sites have only a trivial leg. The log price at zero
is set to zero, as in the upstream representation. -/
structure Compatible where
  price {I : Type} [Fintype I] (T : Raw.{0} I ℂ) (x : I → Plane) : ℝ
  wire (x : Fin 2 → Plane) :
    price (Raw.diagonal (Fin 2) ℂ (Fin 2)) x = dist (x 0) (x 1)
  sites {J : Type} [Fintype J] [Nontrivial J] (e : J ↪ Plane) :
    ∃ (φ : PointSpectrum J) (c : ℝ), 0 < c ∧
      ∀ {I : Type} [Fintype I] (T : Raw.{0} I ℂ) (σ : I → J),
        price T (e ∘ σ) = rawLogPrice φ c (T.group σ)

def compatible (P : System) : Compatible where
  price := P.price
  wire := P.wire
  sites := by
    intro J _ _ e
    rcases P.zero_or_common_group_price e with h | h
    · obtain ⟨i,j,hij⟩ := exists_pair_ne J
      have he : dist (e i) (e j) = 0 :=
        (P.wire (e ∘ ![i,j])).symm.trans (h (Raw.diagonal (Fin 2) ℂ (Fin 2)) ![i,j])
      exact False.elim (hij (e.injective (dist_eq_zero.mp he)))
    · exact h

theorem containing_sites {I : Type} [Fintype I] (x y : I → Plane) :
    ∃ (S : Finset Plane) (_ : Nontrivial S) (e : S ↪ Plane) (a b : I → S),
      e ∘ a = x ∧ e ∘ b = y := by
  let S := insert (xy (0,0)) (insert (xy (0,1)) (Finset.univ.image x ∪ Finset.univ.image y))
  have hn : Nontrivial S :=
    ⟨⟨⟨xy (0,0),by simp [S]⟩,⟨xy (0,1),by simp [S]⟩,by simp [xy.injective.eq_iff]⟩⟩
  refine ⟨S,hn,⟨Subtype.val,Subtype.val_injective⟩,fun i => ⟨x i,?_⟩,
    fun j => ⟨y j,?_⟩,rfl,rfl⟩
  · simp [S]
  · simp [S]

theorem Compatible.transport (H : Compatible) {I : Type} [Fintype I]
    (T : Raw.{0} I ℂ) (x y : I → Plane) :
    dist (H.price T x) (H.price T y) ≤
      ∑ i, dist (x i) (y i) * Real.logb 2 (Fintype.card (T.Leg i)) := by
  obtain ⟨S,_,e,a,b,rfl,rfl⟩ := containing_sites x y
  obtain ⟨φ,c,hc,h⟩ := H.sites e
  have hd (i j : S) : rawWireDistance φ c i j = dist (e i) (e j) :=
    (h (Raw.diagonal (Fin 2) ℂ (Fin 2)) ![i,j]).symm.trans (H.wire (e ∘ ![i,j]))
  rw [h T a,h T b,Real.dist_eq]
  simpa only [hd,Function.comp_apply] using rawLogPrice_transport φ c hc.le T a b

theorem Compatible.diameter (H : Compatible) {I : Type} [Fintype I]
    (x : I → Plane) (i j : I) :
    dist (x i) (x j) ≤ H.price (Raw.diagonal I ℂ (Fin 2)) x := by
  obtain ⟨S,_,e,a,b,hx,_⟩ := containing_sites x x
  obtain ⟨φ,c,hc,h⟩ := H.sites e
  have hd : rawWireDistance φ c (a i) (a j) = dist (e (a i)) (e (a j)) :=
    (h (Raw.diagonal (Fin 2) ℂ (Fin 2)) ![a i,a j]).symm.trans (H.wire (e ∘ ![a i,a j]))
  rw [← hx,h _ a]
  exact hd ▸ rawWireDistance_le_group_diagonal φ hc.le a i j

def Compatible.system (H : Compatible) : System := by
  refine { price := H.price
           wire := H.wire
           transport := H.transport
           dist_le_diagonal := H.diameter
           zero_tensor := ?_
           collapsed := ?_
           group := ?_
           normalized := ?_ }
  · intro I _ T hT x
    obtain ⟨S,_,e,a,b,hx,_⟩ := containing_sites x x
    obtain ⟨φ,c,_,h⟩ := H.sites e
    rw [← hx,h T a]
    exact rawLogPrice_zero φ c _ (funext fun y => congrFun hT _)
  · intro I _ T z
    let x : Unit → Plane := fun _ => z
    obtain ⟨S,_,e,a,b,hx,_⟩ := containing_sites x x
    obtain ⟨φ,c,hc,h⟩ := H.sites e
    have hz : e (a ()) = z := congrFun hx ()
    rw [← hz]
    exact (h T (fun _ => a ())).trans (rawLogPrice_const φ c hc.le T _)
  · intro I J _ _ T σ x
    obtain ⟨S,_,e,a,b,hx,_⟩ := containing_sites x x
    obtain ⟨φ,c,_,h⟩ := H.sites e
    rw [← hx,Function.comp_assoc,h T (a ∘ σ),h (T.group σ) a]
    unfold rawLogPrice
    rw [ofRaw_eq_iff.mpr (Raw.group_group_equivalent T σ a)]
  · intro I _ _ e
    obtain ⟨φ,c,_,h⟩ := H.sites e
    obtain ⟨ψ,hψ⟩ := rawLogPrice_group_embedding φ (Function.Embedding.refl I) c
    refine ⟨ψ,fun T _ => ?_⟩
    exact (h T id).trans ((hψ T).trans
      (congrArg (· * Real.logb 2 (ψ.val (ofRaw T) : ℝ))
        (h (Raw.diagonal I ℂ (Fin 2)) id).symm))

end ATG.A.Network
