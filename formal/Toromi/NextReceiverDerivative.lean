import Toromi.NextReceiverBase

namespace Toromi.NextReceiver
open Sobolev PeriodicStability CubicReference OpeningPolynomial
noncomputable section

/-- Exact polarization along every admissible direction at the opening shear. -/
theorem polarize (v : SuccessorProcedure.State) (s : ℝ) :
    rate (CubicReference.ref 0 + s • v.val) =
      rate (CubicReference.ref 0) + s*linear v.val + s^2*rate v.val := by
  let a := MildState.packed _ (CubicReference.reference_regular 3 0) (CubicReference.reference_admissible 0)
  let b := MildState.packed v.val (lower_order v.property.1.1 (by decide : 3 ≤ 5) v.property.2) v.property.1
  have atA : MildState.raw a = CubicReference.ref 0 := by
    funext k
    exact PeriodicL2.unweight_modes (E := a.val) (CubicReference.reference_admissible 0).1 (fun _ => rfl) k
  have atB : MildState.raw b = v.val := by
    funext k
    exact PeriodicL2.unweight_modes (E := b.val) v.property.1.1 (fun _ => rfl) k
  have atS : MildState.raw (a + s • b) = CubicReference.ref 0 + s • v.val := by rw [raw_sum,raw_scale,atA,atB]
  unfold rate linear
  rw [←atS,←atA,←atB]
  simp only [←decode_product]
  simp only [MildState.bounded_product.add_left,MildState.bounded_product.add_right,
    MildState.bounded_product.smul_left,MildState.bounded_product.smul_right,map_add,map_smul,smul_eq_mul]
  ring

theorem directional_derivative (v : SuccessorProcedure.State) :
    HasDerivAt (fun s : ℝ => rate (CubicReference.ref 0+s • v.val)) (linear v.val) 0 := by
  simp_rw [polarize]
  have h := ((hasDerivAt_const (0:ℝ) (rate (CubicReference.ref 0))).add
    ((hasDerivAt_id 0).mul_const (linear v.val))).add
    (((hasDerivAt_id 0).pow 2).mul_const (rate v.val))
  convert! h using 1
  simp

end
end Toromi.NextReceiver
