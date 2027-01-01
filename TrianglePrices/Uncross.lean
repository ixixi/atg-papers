module

public import TrianglePrices.Bounds
public import OAI.LinearAlgebra.SpectralBooks.PlacedLabelCopy

@[expose] public section

/-! Subtract the price of the diagonal returned by the four-site restriction. -/
noncomputable section
open scoped Classical
namespace TrianglePrices
open OAI.LinearAlgebra.SpectralBooks
open SiteTensor

variable {S : Type} [MetricSpace S] (P : SpectralPlacementPrices ℂ S)

theorem charge_uncross_raw (p : Fin 4 → S) :
    P.price excite (p ∘ outer) + dist (p 1) (p 2) ≤
    P.price excite (p ∘ leftSide) + P.price excite (p ∘ rightSide) := by
  have h := P.copyLabel_price_le target p rightSide (q:=2) (by decide)
    (fun a => a) (fun b => b.2) same_bit
  rw [Nat.cast_ofNat,Real.logb_self_eq_one (by norm_num),mul_one,P.group] at h
  change P.price copied p ≤ P.price target p +
    (P.price (tripleBit.group rightSide) p - dist (p 1) (p 2)) at h
  have hin := price_le_closure P p (T:=target) (U:=double) gate_closure
  have hout := price_le P p record_restricts
  unfold double at hin
  unfold recorded at hout
  rw [price_product P p ((excite.group_ne_zero_iff _).mpr excite_ne_zero)
        ((excite.group_ne_zero_iff _).mpr excite_ne_zero)] at hin
  rw [price_product P p ((excite.group_ne_zero_iff _).mpr excite_ne_zero)
        ((tripleBit.group_ne_zero_iff _).mpr tripleBit_ne_zero)] at hout
  rw [P.group,P.group,P.group]
  linarith only [h,hin,hout]

theorem charge_uncross (x i j k : S) :
    charge P x j k + dist i j ≤ charge P x i j + charge P i j k := by
  have h := charge_uncross_raw P ![x,i,j,k]
  rw [show (![x,i,j,k] ∘ outer) = ![x,j,k] by funext t; fin_cases t <;> rfl,
    show (![x,i,j,k] ∘ leftSide) = ![x,i,j] by funext t; fin_cases t <;> rfl,
    show (![x,i,j,k] ∘ rightSide) = ![i,j,k] by funext t; fin_cases t <;> rfl] at h
  exact h

end TrianglePrices
