import Toromi.NextReceiverBase
import Toromi.NextDataDifferential

namespace Toromi.NextReceiver
open Sobolev PeriodicStability CubicReference EndpointConversion CubicData
noncomputable section

theorem Y_row (p : Poly) : Y (coefficients p m) = (NextData.Y (coeff p NextData.m) : ℝ) := by
  rw [Y_eq]
  simp [coefficients,m,NextData.m,NextData.Y,wave,Interpretation.component,Interpretation.embed]

theorem reference_rate (t : ℝ) : rate (ref t) =
    73/3456*t^4 - 191/3456*t^5 + 469/6912*t^6 := by
  have h (j : ℕ) (hj : j < 7) : Y (level j m) = (NextData.fDegree j : ℝ) :=
    (Y_row _).trans (congrArg ((↑) : ℚ → ℝ) (NextData.rate_layers ⟨j,hj⟩))
  rw [rate,expanded]
  simp only [map_add,map_smul,smul_eq_mul]
  simp (disch := decide) only [h]
  norm_num [NextData.fDegree]
  ring

private theorem zero_cross (j : Fin 4) :
    NextData.Y (coeff (Sparse.B C0 (jet j.val)) NextData.m) = 0 ∧
    NextData.Y (coeff (Sparse.B (jet j.val) C0) NextData.m) = 0 := by
  fin_cases j <;> simp only [jet,Sparse.at_B,cache2_eq,cache3_eq] <;> decide +kernel

private theorem zero_modes (j : Fin 4) :
    Y (bilinear (coefficients C0) (coefficients (jet j.val)) m) = 0 ∧
    Y (bilinear (coefficients (jet j.val)) (coefficients C0) m) = 0 := by
  simp only [←FiniteEvolution.bilinear,Y_row,(zero_cross j).1,(zero_cross j).2,Rat.cast_zero,and_self]

theorem linear_ref (t : ℝ) : linear (ref t) = 0 := by
  let pack (p : Poly) (hp : admissible (coefficients p)) :=
    MildState.packed _ (finite_square_summable 3 p) hp
  let a := pack C0 OpeningPolynomial.legalA
  let b := pack C1 OpeningPolynomial.legalD
  let c := pack C2 OpeningPolynomial.legalH
  let d := pack C3 (FiniteEvolution.admissible _ c3_legal.1 c3_legal.2.1 c3_legal.2.2)
  let v := polynomial t a b c d
  have ha0 : MildState.raw a = coefficients C0 := OpeningPolynomial.raw_table C0 _
  have hb : MildState.raw b = coefficients C1 := OpeningPolynomial.raw_table C1 _
  have hc : MildState.raw c = coefficients C2 := OpeningPolynomial.raw_table C2 _
  have hd : MildState.raw d = coefficients C3 := OpeningPolynomial.raw_table C3 _
  have hv : MildState.raw v = ref t := by
    simp only [v,ref,polynomial,OpeningPolynomial.raw_sum,OpeningPolynomial.raw_scale,ha0,hb,hc,hd]
  have ha : MildState.raw a = ref 0 := ha0.trans ref_zero.symm
  rw [linear,←ha,←hv,←OpeningPolynomial.decode_product,←OpeningPolynomial.decode_product]
  have addL (x y z : MildState.State) : MildState.product (x+y) z = MildState.product x z + MildState.product y z :=
    MildState.bounded_product.add_left x y z
  have addR (x y z : MildState.State) : MildState.product x (y+z) = MildState.product x y + MildState.product x z :=
    MildState.bounded_product.add_right x y z
  have scaleL (r : ℝ) (x y : MildState.State) : MildState.product (r • x) y = r • MildState.product x y :=
    MildState.bounded_product.smul_left r x y
  have scaleR (r : ℝ) (x y : MildState.State) : MildState.product x (r • y) = r • MildState.product x y :=
    MildState.bounded_product.smul_right r x y
  simp only [v,polynomial,addL,addR,scaleL,scaleR,map_add,map_smul,
    OpeningPolynomial.decode_product,ha0,hb,hc,hd,smul_eq_mul]
  have l0 : Y (bilinear (coefficients C0) (coefficients C0) m) = 0 := (zero_modes 0).1
  have l1 : Y (bilinear (coefficients C0) (coefficients C1) m) = 0 := (zero_modes 1).1
  have r1 : Y (bilinear (coefficients C1) (coefficients C0) m) = 0 := (zero_modes 1).2
  have l2 : Y (bilinear (coefficients C0) (coefficients C2) m) = 0 := (zero_modes 2).1
  have r2 : Y (bilinear (coefficients C2) (coefficients C0) m) = 0 := (zero_modes 2).2
  have l3 : Y (bilinear (coefficients C0) (coefficients C3) m) = 0 := (zero_modes 3).1
  have r3 : Y (bilinear (coefficients C3) (coefficients C0) m) = 0 := (zero_modes 3).2
  simp [l0,l1,l2,l3,r1,r2,r3]

end
end Toromi.NextReceiver
