import Toromi.NextDataTest

namespace Toromi.NextData
open Sparse CubicData

set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

theorem signed_nodup (s : Bool) : ((signedW s).map Mode.k).Nodup := by
  cases s <;> decide +kernel

theorem signed_misses_jet (s : Bool) (j : Fin 4) :
    ∀ r ∈ signedW s, coeff (jet j.val) r.k = Vec.zero := by
  cases s <;> fin_cases j <;> simp only [jet,cache2_eq,cache3_eq] <;> decide +kernel

private theorem dot_add (v x y : Vec) :
    (dot v.conj (x.plus y)).re = (dot v.conj x).re + (dot v.conj y).re := by
  simp [dot,Vec.plus,Gaussian.plus,Gaussian.times]
  ring

private theorem dot_scale (v x : Vec) (c : ℚ) :
    (dot v.conj (x.scale c)).re = c*(dot v.conj x).re := by
  simp [dot,Vec.scale,Gaussian.scale,Gaussian.plus,Gaussian.times]
  ring

theorem pairing_merge (p a b : Poly) : pairing p (merge a b) = pairing p a + pairing p b := by
  induction p with
  | nil => simp [pairing]
  | cons r p ih =>
    simp only [pairing,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,at_merge,dot_add]
    ring

theorem pairing_scale (p a : Poly) (c : ℚ) : pairing p (scale c a) = c * pairing p a := by
  induction p with
  | nil => simp [pairing]
  | cons r p ih =>
    simp only [pairing,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,at_scale,dot_scale,mul_add]

theorem nonlinear_prices (s : Bool) (j : Fin 7) :
    pairing (signedW s) (layer j.val) = price s j.val := by
  have hj (i : Fin 4) : pairing (signedW s) (jet i.val) = 0 ∧
      pairing (signedW s) (laplacian 1 (jet i.val)) = 0 := by
    cases s <;> fin_cases i <;> simp only [jet,cache2_eq,cache3_eq] <;> decide +kernel
  have h0 : pairing (signedW s) C0 = 0 ∧ pairing (signedW s) (laplacian 1 C0) = 0 := hj 0
  have h1 : pairing (signedW s) C1 = 0 ∧ pairing (signedW s) (laplacian 1 C1) = 0 := hj 1
  have h2 : pairing (signedW s) C2 = 0 ∧ pairing (signedW s) (laplacian 1 C2) = 0 := hj 2
  have h3 : pairing (signedW s) C3 = 0 ∧ pairing (signedW s) (laplacian 1 C3) = 0 := hj 3
  have h := signed_prices s j
  fin_cases j <;>
    simpa only [residual,pairing_scale,pairing_merge,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,
      mul_zero,zero_add,neg_one_mul,neg_neg] using h

end Toromi.NextData
