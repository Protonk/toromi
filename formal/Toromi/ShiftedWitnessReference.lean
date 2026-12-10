import Toromi.ShiftedWitnessData
import Toromi.NextWitness
import Toromi.NextEstimates
import Toromi.NextReferenceRate

namespace Toromi.NextWitness.Shifted
open Sobolev PeriodicStability EndpointConversion CubicData CubicReference
open OpeningPolynomial (row raw_sum raw_scale raw_table coeff_lap coeff_merge coeff_scale decode_product)
open SuccessorBudget FixedReceiver PeriodicL2 Set
noncomputable section

/-- Evaluate four images of the original jets, with the absolute reference clock. -/
def jetEval {X : Type*} [AddCommGroup X] [Module ℝ X] (t : ℝ) (f : Poly → X) : X :=
  polynomial t (f C0) (f C1) (f C2) (f C3)

def field (b : Bool) (t : ℝ) : Coeffs := ref t + tau^4 • coefficients (correction b)
def curve (b : Bool) (q : ℕ) (t : ℝ) : Hilbert := reference q t + tau^4 • row q (correction b)

theorem modes (b : Bool) (q : ℕ) (t : ℝ) (k : Lattice) :
    curve b q t k = PeriodicStability.weighted q (field b t) k := by
  change reference q t k + tau^4 • (length k^q • coefficients (correction b) k) = _
  rw [reference_mode]
  simp only [field,PeriodicStability.weighted,Pi.add_apply,Pi.smul_apply,smul_add]
  module

theorem reg (b : Bool) (q : ℕ) (t : ℝ) : regular q (field b t) := by
  have h := (lp.memℓp (curve b q t)).summable (by norm_num : 0 < (2:ENNReal).toReal)
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,modes,norm_weighted,regular] using h

private def pack (p : Poly) (hp : admissible (coefficients p)) : MildState.State :=
  MildState.packed _ (finite_square_summable 3 p) hp

private theorem as_coeff (p : Poly) (hp : admissible (coefficients p)) :
    MildState.raw (pack p hp) = coefficients p := raw_table p hp

private def cubic (t : ℝ) : MildState.State :=
  polynomial t (pack C0 OpeningPolynomial.legalA) (pack C1 OpeningPolynomial.legalD)
    (pack C2 OpeningPolynomial.legalH) (pack C3 (FiniteEvolution.admissible _
      c3_legal.1 c3_legal.2.1 c3_legal.2.2))

private def perturbation (b : Bool) : MildState.State :=
  pack (correction b) (FiniteEvolution.admissible _ (correction_geometry b).1
    (correction_geometry b).2.1 (correction_geometry b).2.2.1)

private theorem a_coeff : MildState.raw (pack C0 OpeningPolynomial.legalA) = coefficients C0 :=
  as_coeff C0 OpeningPolynomial.legalA
private theorem b_coeff : MildState.raw (pack C1 OpeningPolynomial.legalD) = coefficients C1 :=
  as_coeff C1 OpeningPolynomial.legalD
private theorem c_coeff : MildState.raw (pack C2 OpeningPolynomial.legalH) = coefficients C2 :=
  as_coeff C2 OpeningPolynomial.legalH

private theorem raw_cubic (t : ℝ) : MildState.raw (cubic t) = ref t := by
  simp only [cubic,ref,polynomial,raw_sum,raw_scale,a_coeff,b_coeff,c_coeff,as_coeff]

private theorem raw_shifted (b : Bool) (t : ℝ) :
    MildState.raw (cubic t+tau^4 • perturbation b) = field b t := by
  rw [raw_sum,raw_scale,raw_cubic,perturbation,as_coeff]; rfl

theorem legal (b : Bool) (t : ℝ) : admissible (field b t) :=
  raw_shifted b t ▸ MildState.raw_admissible _

theorem initial (b : Bool) : field b tau = (state b).val := by
  have clock : (ProducedMode.tau:ℝ) = tau := by norm_num [ProducedMode.tau,tau]
  change ref tau + tau^4 • coefficients (correction b) = coefficients (snapshot b)
  simp only [snapshot,offset,CubicData.reference,coeff_merge,coeff_scale,Rat.cast_pow,clock,ref,polynomial]
  abel

def cross (b side : Bool) (t : ℝ) (k : Lattice) : CVec :=
  jetEval t (fun a => coefficients (orderedCross b side a) k)

def crossRow (b side : Bool) (t : ℝ) : Hilbert :=
  jetEval t (fun a => row 3 (orderedCross b side a))

private theorem poly_mode (t : ℝ) (a b c d : Hilbert) (k : Lattice) :
    polynomial t a b c d k = polynomial t (a k) (b k) (c k) (d k) := rfl

theorem cross_mode (b side : Bool) (t : ℝ) (k : Lattice) :
    crossRow b side t k = length k^3 • cross b side t k := by
  rw [crossRow,jetEval,poly_mode,cross,jetEval]
  change polynomial t (length k^3 • _) (length k^3 • _) (length k^3 • _) (length k^3 • _) = _
  unfold polynomial; module

private theorem addL (x y z : MildState.State) : MildState.product (x+y) z =
    MildState.product x z + MildState.product y z := MildState.bounded_product.add_left x y z
private theorem addR (x y z : MildState.State) : MildState.product x (y+z) =
    MildState.product x y + MildState.product x z := MildState.bounded_product.add_right x y z
private theorem scaleL (r : ℝ) (x y : MildState.State) : MildState.product (r • x) y =
    r • MildState.product x y := MildState.bounded_product.smul_left r x y
private theorem scaleR (r : ℝ) (x y : MildState.State) : MildState.product x (r • y) =
    r • MildState.product x y := MildState.bounded_product.smul_right r x y

private theorem decoded_left (b : Bool) (t : ℝ) (k : Lattice) :
    OpeningPolynomial.decode k (MildState.product (perturbation b) (cubic t)) = cross b true t k := by
  simp only [cubic,perturbation,cross,jetEval,polynomial,addR,scaleR,map_add,map_smul,decode_product,
    a_coeff,b_coeff,c_coeff,as_coeff,orderedCross,if_true,FiniteEvolution.bilinear]

private theorem decoded_right (b : Bool) (t : ℝ) (k : Lattice) :
    OpeningPolynomial.decode k (MildState.product (cubic t) (perturbation b)) = cross b false t k := by
  simp only [cubic,perturbation,cross,jetEval,polynomial,addL,scaleL,map_add,map_smul,decode_product,
    a_coeff,b_coeff,c_coeff,as_coeff,orderedCross,Bool.false_eq_true,if_false,FiniteEvolution.bilinear]

private theorem decoded_self (b : Bool) (k : Lattice) :
    OpeningPolynomial.decode k (MildState.product (perturbation b) (perturbation b)) = 0 := by
  rw [decode_product,perturbation,as_coeff,←FiniteEvolution.bilinear,(correction_geometry b).2.2.2.1]
  apply coefficients_zero
  rfl

/-- The entire quadratic forcing splits into the old forcing and both orders
of the mixed term. The full self-product of the four-mode perturbation is zero. -/
theorem product (b : Bool) (t : ℝ) (k : Lattice) :
    bilinear (field b t) (field b t) k =
      bilinear (ref t) (ref t) k + tau^4 • (cross b true t k + cross b false t k) := by
  rw [←raw_shifted,←decode_product]
  simp only [addL,addR,scaleL,scaleR,map_add,map_smul,decoded_left,decoded_right,decoded_self,smul_zero,
    add_zero]
  rw [decode_product,raw_cubic]
  module

def residue (b : Bool) (t : ℝ) : Hilbert :=
  CubicReference.residual 3 t -
    tau^4 • (row 3 (Toromi.laplacian 1 (correction b)) + crossRow b true t + crossRow b false t)

theorem equation (b : Bool) (t : ℝ) (k : Lattice) :
    velocity 3 t k = PeriodicStability.weighted 3 (vectorField 1 (field b t)) k + residue b t k := by
  rw [residue_equation]
  let w := length k^3
  change w • vectorField 1 (ref t) k + CubicReference.residual 3 t k =
    w • vectorField 1 (field b t) k + (CubicReference.residual 3 t k -
      tau^4 • (w • coefficients (Toromi.laplacian 1 (correction b)) k + crossRow b true t k + crossRow b false t k))
  simp only [vectorField,one_smul,product]
  simp only [cross_mode,coeff_lap,PeriodicStability.laplacian,field,
    Pi.add_apply,Pi.smul_apply,w]
  module

end
end Toromi.NextWitness.Shifted
