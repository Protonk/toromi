import Toromi.CubicData
import Toromi.OpeningPolynomial
import Toromi.FixedReceiver
import Toromi.SuccessorBudget

namespace Toromi.CubicReference
open Sobolev PeriodicStability EndpointConversion CubicData
open OpeningPolynomial
open Set
noncomputable section

def endTime := SuccessorBudget.tau + SuccessorBudget.duration

def polynomial {X : Type*} [AddCommGroup X] [Module ℝ X] (t : ℝ) (a b c d : X) :=
  a + t • b + t^2 • c + t^3 • d

def ref (t : ℝ) : Coeffs := polynomial t (coefficients C0) (coefficients C1) (coefficients C2) (coefficients C3)

def reference (s : ℕ) (t : ℝ) : Hilbert := polynomial t (row s C0) (row s C1) (row s C2) (row s C3)

/-- Time derivative of the reference in the weighted Hilbert coordinates of order s. -/
def velocity (s : ℕ) (t : ℝ) : Hilbert := row s C1 + (2*t) • row s C2 + (3*t^2) • row s C3

def residual (s : ℕ) (t : ℝ) : Hilbert :=
  t^3 • row s (CubicData.residual 3) + t^4 • row s (CubicData.residual 4) +
  t^5 • row s (CubicData.residual 5) + t^6 • row s (CubicData.residual 6)

theorem reference_mode (s : ℕ) (t : ℝ) (k : Lattice) :
    reference s t k = PeriodicStability.weighted s (ref t) k := by
  change length k^s • coefficients C0 k + t • (length k^s • coefficients C1 k) +
    t^2 • (length k^s • coefficients C2 k) + t^3 • (length k^s • coefficients C3 k) = _
  simp only [ref,polynomial,PeriodicStability.weighted,Pi.add_apply,Pi.smul_apply,smul_add]
  module

theorem reference_regular (s : ℕ) (t : ℝ) : regular s (ref t) := by
  have h := (lp.memℓp (reference s t)).summable (by norm_num : 0 < (2:ENNReal).toReal)
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,reference_mode,norm_weighted,regular] using h

private def state0 := MildState.packed _ (finite_square_summable 3 C0) legalA
private def state1 := MildState.packed _ (finite_square_summable 3 C1) legalD
private def state2 := MildState.packed _ (finite_square_summable 3 C2) legalH
private theorem legal3 : admissible (coefficients C3) :=
  FiniteEvolution.admissible _ c3_legal.1 c3_legal.2.1 c3_legal.2.2
private def state3 := MildState.packed _ (finite_square_summable 3 C3) legal3
private def state (t : ℝ) := polynomial t state0 state1 state2 state3

private theorem raw0 : MildState.raw state0 = coefficients C0 := raw_table C0 legalA
private theorem raw1 : MildState.raw state1 = coefficients C1 := raw_table C1 legalD
private theorem raw2 : MildState.raw state2 = coefficients C2 := raw_table C2 legalH
private theorem raw3 : MildState.raw state3 = coefficients C3 := raw_table C3 legal3

private theorem state_modes (t : ℝ) : MildState.raw (state t) = ref t := by
  simp only [state,ref,polynomial,raw_sum,raw_scale,raw0,raw1,raw2,raw3]

theorem reference_admissible (t : ℝ) : admissible (ref t) := state_modes t ▸ MildState.raw_admissible (state t)

def level (i : ℕ) (k : Lattice) := coefficients (CubicData.layer i) k

/-- All sixteen ordered products enter these seven full projected time coefficients. -/
theorem expanded (t : ℝ) (k : Lattice) :
    bilinear (ref t) (ref t) k = level 0 k + t • level 1 k + t^2 • level 2 k +
      t^3 • level 3 k + t^4 • level 4 k + t^5 • level 5 k + t^6 • level 6 k := by
  rw [←state_modes,←decode_product]
  have addL (x y z : MildState.State) : MildState.product (x+y) z = MildState.product x z + MildState.product y z :=
    MildState.bounded_product.add_left x y z
  have addR (x y z : MildState.State) : MildState.product x (y+z) = MildState.product x y + MildState.product x z :=
    MildState.bounded_product.add_right x y z
  have scaleL (r : ℝ) (x y : MildState.State) : MildState.product (r • x) y = r • MildState.product x y :=
    MildState.bounded_product.smul_left r x y
  have scaleR (r : ℝ) (x y : MildState.State) : MildState.product x (r • y) = r • MildState.product x y :=
    MildState.bounded_product.smul_right r x y
  simp only [state,polynomial,addL,addR,scaleL,scaleR,map_add,map_smul,decode_product,
    raw0,raw1,raw2,raw3,level,CubicData.layer,CubicData.ordered,CubicData.jet,coeff_merge,
    Pi.add_apply,FiniteEvolution.bilinear]
  module

/-- The full real-time cubic residual, on every key. Vanishing lower coefficients
are consequences of the three jet equations and the unforced vector field. -/
theorem residue_equation (t : ℝ) (k : Lattice) :
    velocity 3 t k = PeriodicStability.weighted 3 (vectorField 1 (ref t)) k + residual 3 t k := by
  let L (a : Poly) := coefficients (Toromi.laplacian 1 a) k
  have c1 : coefficients C1 k = L C0 + level 0 k := by
    change coefficients (Sparse.merge _ _) k = _
    rw [coeff_merge]
    rfl
  have c2 : (2:ℝ) • coefficients C2 k = L C1 + level 1 k := by
    simp only [C2,coeff_scale,ThreeShear.second,coeff_merge,Pi.add_apply,Pi.smul_apply,level,
      CubicData.layer,CubicData.ordered,CubicData.jet,smul_smul,L]
    norm_num
    abel
  have c3 : (3:ℝ) • coefficients C3 k = L C2 + level 2 k := by
    simp only [C3,driver2,coeff_scale,coeff_merge,Pi.add_apply,Pi.smul_apply,level,
      CubicData.layer,CubicData.ordered,CubicData.jet,smul_smul,L]
    norm_num
  have lap : PeriodicStability.laplacian (ref t) k = L C0 + t • L C1 + t^2 • L C2 + t^3 • L C3 := by
    dsimp only [L]
    simp only [coeff_lap,PeriodicStability.laplacian,ref,polynomial,Pi.add_apply,Pi.smul_apply,smul_add]
    module
  have d3 : coefficients (CubicData.residual 3) k = -(L C3 + level 3 k) := by
    simp only [CubicData.residual,coeff_scale,Pi.smul_apply,coeff_merge,Pi.add_apply,L,level]
    norm_num
    abel
  have d4 : coefficients (CubicData.residual 4) k = -level 4 k := by simp [CubicData.residual,coeff_scale,level]
  have d5 : coefficients (CubicData.residual 5) k = -level 5 k := by simp [CubicData.residual,coeff_scale,level]
  have d6 : coefficients (CubicData.residual 6) k = -level 6 k := by simp [CubicData.residual,coeff_scale,level]
  let W := length k^3
  change W • coefficients C1 k + (2*t) • (W • coefficients C2 k) + (3*t^2) • (W • coefficients C3 k) =
    W • vectorField 1 (ref t) k + (t^3 • (W • coefficients (CubicData.residual 3) k) +
    t^4 • (W • coefficients (CubicData.residual 4) k) + t^5 • (W • coefficients (CubicData.residual 5) k) +
    t^6 • (W • coefficients (CubicData.residual 6) k))
  have two : (2*t) • (W • coefficients C2 k) = (W*t) • ((2:ℝ) • coefficients C2 k) := by module
  have three : (3*t^2) • (W • coefficients C3 k) = (W*t^2) • ((3:ℝ) • coefficients C3 k) := by module
  rw [two,three,c3,c2,c1]
  simp only [vectorField,one_smul,lap,expanded,d3,d4,d5,d6]
  module

theorem reference_derivative (s : ℕ) (t : ℝ) : HasDerivAt (reference s) (velocity s t) t := by
  have a := hasDerivAt_const t (row s C0)
  have b := (hasDerivAt_id t).smul_const (row s C1)
  have c := ((hasDerivAt_id t).fun_pow 2).smul_const (row s C2)
  have d := ((hasDerivAt_id t).fun_pow 3).smul_const (row s C3)
  change HasDerivAt (fun z : ℝ => row s C0 + z • row s C1 + z^2 • row s C2 + z^3 • row s C3) _ _
  simpa [velocity] using ((a.fun_add b).fun_add c).fun_add d

theorem at_zero (s : ℕ) : reference s 0 = row s C0 := by simp [reference,polynomial]
theorem ref_zero : ref 0 = coefficients C0 := by simp [ref,polynomial]

end
end Toromi.CubicReference
