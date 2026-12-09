import Toromi.MildState
import Toromi.FiniteEvolution
import Toromi.PeriodicL2
import Mathlib.Tactic.Module

namespace Toromi.OpeningPolynomial
open Sobolev PeriodicStability MildState EndpointConversion
noncomputable section

def A := ThreeShear.input 2
def D := ThreeShear.first 1 A
def H := Sparse.scale (1/2) (ThreeShear.second 1 A D)
def defect := ThreeShear.residual A D H

set_option maxRecDepth 32768 in
private theorem legalA : admissible (coefficients A) := by
  apply FiniteEvolution.admissible <;> decide +kernel

set_option maxRecDepth 32768 in
private theorem legalD : admissible (coefficients D) := by
  apply FiniteEvolution.admissible <;> decide +kernel

set_option maxRecDepth 32768 in
private theorem legalH : admissible (coefficients H) := by
  apply FiniteEvolution.admissible <;> decide +kernel

set_option maxRecDepth 32768 in
theorem gradient_budget : ProducedMode.majorant 1 A + ProducedMode.majorant 1 D +
    ProducedMode.majorant 1 H ≤ 107 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem residual_budget : ProducedMode.majorant 0 (defect 2) + ProducedMode.majorant 0 (defect 3) +
    ProducedMode.majorant 0 (defect 4) ≤ 632 := by decide +kernel

private def row (s : ℕ) (a : Poly) := pack s (coefficients a) (finite_square_summable s a)
private def polynomial {X : Type*} [AddCommGroup X] [Module ℝ X] (t : ℝ) (a d h : X) :=
  a + t • d + t^2 • h

def ref (t : ℝ) : Coeffs := polynomial t (coefficients A) (coefficients D) (coefficients H)
def reference (s : ℕ) (t : ℝ) : Hilbert := polynomial t (row s A) (row s D) (row s H)
def velocity (s : ℕ) (t : ℝ) : Hilbert := row s D + (2*t) • row s H
def residual (s : ℕ) (t : ℝ) : Hilbert :=
  t^2 • row s (defect 2) + t^3 • row s (defect 3) + t^4 • row s (defect 4)

/-- Rational arithmetic and evaluation at physical real time share the same coefficients. -/
private theorem coeff_merge (a b : Poly) : coefficients (Sparse.merge a b) = coefficients a + coefficients b := by
  funext k
  change packed (coeff (Sparse.merge a b) _) = _
  rw [Sparse.at_merge,packed_add]
  rfl

private theorem coeff_scale (t : ℚ) (a : Poly) : coefficients (Sparse.scale t a) = (t:ℝ) • coefficients a := by
  funext k
  change packed (coeff (Sparse.scale t a) _) = (t:ℝ) • packed (coeff a _)
  rw [Sparse.at_scale]
  ext j
  fin_cases j <;> apply Complex.ext <;> simp [EndpointConversion.packed, Interpretation.component, Interpretation.embed,
    Vec.scale, Gaussian.scale,Complex.mul_re,Complex.mul_im]

private theorem coeff_lap (a : Poly) :
    coefficients (Toromi.laplacian 1 a) = PeriodicStability.laplacian (coefficients a) := by
  funext k
  have eq := FiniteEvolution.rhs 1 a k
  simp only [ThreeShear.first,coeff_merge,Pi.add_apply,FiniteEvolution.bilinear,
    vectorField,Rat.cast_one,one_smul,add_left_inj] at eq
  exact eq

private theorem coeff_B (a b : Poly) :
    coefficients (Sparse.B a b) = PeriodicStability.bilinear (coefficients a) (coefficients b) :=
  funext (FiniteEvolution.bilinear a b)

theorem reference_mode (s : ℕ) (t : ℝ) (k : Lattice) :
    reference s t k = PeriodicStability.weighted s (ref t) k := by
  change PeriodicStability.weighted s (coefficients A) k +
      t • PeriodicStability.weighted s (coefficients D) k +
      t^2 • PeriodicStability.weighted s (coefficients H) k = _
  simp only [ref,polynomial,PeriodicStability.weighted,Pi.add_apply,Pi.smul_apply,smul_add]
  rw [smul_comm t, smul_comm (t^2)]

theorem reference_regular (s : ℕ) (t : ℝ) : regular s (ref t) := by
  have h := (lp.memℓp (reference s t)).summable (by norm_num : 0 < (2:ENNReal).toReal)
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,reference_mode,norm_weighted,regular] using h

private def aS := MildState.packed _ (finite_square_summable 3 A) legalA
private def dS := MildState.packed _ (finite_square_summable 3 D) legalD
private def hS := MildState.packed _ (finite_square_summable 3 H) legalH
private def vS (t : ℝ) := polynomial t aS dS hS

private theorem raw_table (a : Poly) (ok : admissible (coefficients a)) :
    raw (MildState.packed _ (finite_square_summable 3 a) ok) = coefficients a := by
  funext k
  apply PeriodicL2.unweight_modes ok.1 (E := row 3 a) (fun _ => rfl)

private theorem raw_sum (x y : State) : raw (x+y) = raw x+raw y := funext (fun _ => smul_add ..)
private theorem raw_scale (t : ℝ) (x : State) : raw (t • x) = t • raw x := funext (fun k => smul_comm ((length k^3)⁻¹) t ((x:Hilbert) k))

private theorem ref_raw (t : ℝ) : raw (vS t) = ref t := by
  simp [vS,polynomial,raw_sum,raw_scale,aS,dS,hS,raw_table,ref]

theorem reference_admissible (t : ℝ) : admissible (ref t) := ref_raw t ▸ raw_admissible (vS t)

private def decode (k : Lattice) : State →L[ℝ] CVec :=
  (length k^2)⁻¹ • ((lp.evalCLM ℝ (fun _ : Lattice => CVec) 2 k).comp MildState.space.subtypeL)

private theorem decode_product (k : Lattice) (x y : State) :
    decode k (product x y) = PeriodicStability.bilinear (raw x) (raw y) k := by
  change (length k^2)⁻¹ • (length k^2 • PeriodicStability.bilinear (raw x) (raw y) k) = _
  by_cases zero : k=0
  · subst k
    rw [(product_admissible (raw_admissible x) (raw_admissible y) (raw_converges x y)).1]
    simp
  · rw [smul_smul,inv_mul_cancel₀ (pow_ne_zero 2 (zero_lt_one.trans_le (frequency_gap zero)).ne'),one_smul]

private theorem expanded (t : ℝ) (k : Lattice) :
    let b (X Y : Poly) := coefficients (Sparse.B X Y) k
    PeriodicStability.bilinear (ref t) (ref t) k =
      b A A + t • (b A D + b D A) + t^2 • (b A H + b D D + b H A) +
      t^3 • (b D H+b H D) + t^4 • b H H := by
  dsimp only
  rw [← ref_raw, ←decode_product]
  have addL (x y z : State) : product (x+y) z = product x z + product y z := bounded_product.add_left x y z
  have addR (x y z : State) : product x (y+z) = product x y + product x z := bounded_product.add_right x y z
  have scaleL (r : ℝ) (x y : State) : product (r • x) y = r • product x y := bounded_product.smul_left r x y
  have scaleR (r : ℝ) (x y : State) : product x (r • y) = r • product x y := bounded_product.smul_right r x y
  simp only [vS,polynomial,addL,addR,scaleL,scaleR,map_add,map_smul,decode_product,
    aS,dS,hS,raw_table,FiniteEvolution.bilinear]
  module

theorem residue_equation (t : ℝ) (k : Lattice) :
    velocity 3 t k = PeriodicStability.weighted 3 (vectorField 1 (ref t)) k + residual 3 t k := by
  let l (x : Poly) := coefficients (Toromi.laplacian 1 x) k
  let b (x y : Poly) := coefficients (Sparse.B x y) k
  have first : coefficients D k = l A + b A A := by change coefficients (Sparse.merge _ _) k = _; rw [coeff_merge]; rfl
  have second : (2:ℝ) • coefficients H k = l D + (b D A + b A D) := by
    change 2 • coefficients (Sparse.scale (1/2) (ThreeShear.second 1 A D)) k = _
    simp only [coeff_scale,ThreeShear.second,coeff_merge,Pi.add_apply,Pi.smul_apply]
    norm_num [smul_smul,l,b]
  have L : PeriodicStability.laplacian (ref t) k = l A+t • l D+t^2 • l H := by
    dsimp only [l]
    simp only [coeff_lap,PeriodicStability.laplacian,ref,polynomial,Pi.add_apply,Pi.smul_apply,smul_add]
    rw [smul_comm t,smul_comm (t^2)]
  have R2 : coefficients (defect 2) k = -(l H + (b A H+(b D D+b H A))) := by
    change coefficients (Sparse.scale (-1) (Sparse.merge _ (Sparse.merge _ (Sparse.merge _ _)))) k = _
    simp only [coeff_scale,coeff_merge,Pi.smul_apply,Pi.add_apply]
    norm_num [l,b]
    abel
  have R3 : coefficients (defect 3) k = -(b D H+b H D) := by
    change coefficients (Sparse.scale (-1) (Sparse.merge _ _)) k = _
    simp [coeff_scale,coeff_merge,b]
    abel
  have R4 : coefficients (defect 4) k = -(b H H) := by
    change coefficients (Sparse.scale (-1) _) k = _
    simp [coeff_scale,b]
  let W := length k^3
  change W • coefficients D k + (2*t) • (W • coefficients H k) =
    W • vectorField 1 (ref t) k +
    (t^2 • (W • coefficients (defect 2) k) + t^3 • (W • coefficients (defect 3) k) +
       t^4 • (W • coefficients (defect 4) k))
  have jet : (2*t) • (W • coefficients H k) = (W*t) • ((2:ℝ) • coefficients H k) := by module
  rw [jet,second,first]
  simp only [vectorField,one_smul,L,expanded,R2,R3,R4]
  dsimp only [l,b]
  module


theorem gradient {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    Summable (profile 1 (ref t)) ∧ (∑' k, profile 1 (ref t) k) ≤ 107 := by
  have hA := fourier_majorant 1 A
  have hD := fourier_majorant 1 D
  have hH := fourier_majorant 1 H
  let f (k : Lattice) := profile 1 (coefficients A) k + profile 1 (coefficients D) k + profile 1 (coefficients H) k
  have dom : Summable f := (hA.1.add hD.1).add hH.1
  have nn (k) : 0 ≤ profile 1 (ref t) k := mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
  have one (k) : profile 1 (ref t) k ≤ f k := by
    have t2 : t^2 ≤ 1 := by nlinarith [mul_nonneg t0 (sub_nonneg.mpr t1)]
    have e (v : CVec) (q : ℝ) (q0 : 0 ≤ q) (q1 : q ≤ 1) : ‖q • v‖ ≤ ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs,abs_of_nonneg q0]
      exact mul_le_of_le_one_left (norm_nonneg _) q1
    have first := norm_add_le (coefficients A k) (t • coefficients D k)
    have second := norm_add_le (coefficients A k + t • coefficients D k) (t^2 • coefficients H k)
    unfold profile f
    unfold profile
    rw [←mul_add,←mul_add]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (norm_nonneg _) _)
    change ‖coefficients A k + t • coefficients D k + t^2 • coefficients H k‖ ≤ _
    linarith [e (coefficients D k) t t0 t1,e (coefficients H k) (t^2) (sq_nonneg _) t2]
  have hg := Summable.of_nonneg_of_le nn one dom
  refine ⟨hg,(hg.tsum_le_tsum one dom).trans ?_⟩
  simp only [f,(hA.1.add hD.1).tsum_add hH.1,hA.1.tsum_add hD.1]
  have q : (ProducedMode.majorant 1 A:ℝ) + (ProducedMode.majorant 1 D:ℝ) + (ProducedMode.majorant 1 H:ℝ) ≤ 107 := by
    exact_mod_cast gradient_budget
  exact (add_le_add (add_le_add hA.2 hD.2) hH.2).trans q

private theorem unweight_row (a : Poly) :
    ‖PeriodicL2.unweight (row 3 a)‖ ≤ (ProducedMode.majorant 0 a:ℝ) := by
  have h : ‖PeriodicL2.unweight (row 3 a)‖ ≤ ‖row 0 a‖ := by
    apply lp.norm_mono (by norm_num : (2:ENNReal) ≠ 0)
    intro k
    by_cases hk : k=0
    · subst k
      have zero : row 3 a 0 = 0 := by
        change length 0 ^ 3 • coefficients a 0 = 0
        simp [length,vector,EuclideanSpace.norm_eq,Fin.sum_univ_three]
      rw [PeriodicL2.unweight_apply,zero,smul_zero,norm_zero]
      exact norm_nonneg _
    · rw [PeriodicL2.unweight_nonzero hk (a := coefficients a) rfl]
      change ‖coefficients a k‖ ≤ ‖(length k^0) • coefficients a k‖
      simp
  exact h.trans ((weighted_norm (row 0 a) (fun _ => rfl)).trans_le (finite_majorant 0 a))

theorem residue_bound {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    ‖PeriodicL2.unweight (residual 3 t)‖ ≤ 632*t^2 := by
  let x (i : Fin 5) := PeriodicL2.unweight (row 3 (defect i))
  let b (i : Fin 5) := (ProducedMode.majorant 0 (defect i):ℝ)
  have rowbound (i : Fin 5) : ‖x i‖ ≤ b i := unweight_row _
  have nn (i) : 0 ≤ b i := (norm_nonneg _).trans (rowbound i)
  have power (n : ℕ) (le : 2 ≤ n) : t^n ≤ t^2 := pow_le_pow_of_le_one t0 t1 le
  have total : b 2 + b 3 + b 4 ≤ 632 := by dsimp [b]; exact_mod_cast residual_budget
  simp only [residual,map_add,map_smul]
  change ‖(t^2 • x 2 + t^3 • x 3) + t^4 • x 4‖ ≤ _
  calc _ ≤ (‖t^2 • x 2‖ + ‖t^3 • x 3‖) + ‖t^4 • x 4‖ :=
             (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
       _ ≤ t^2*b 2+t^2*b 3+t^2*b 4 := by
            simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg t0 _)]
            exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (rowbound 2) (sq_nonneg _))
              (mul_le_mul (power 3 (by decide)) (rowbound 3) (norm_nonneg _) (sq_nonneg _)))
              (mul_le_mul (power 4 (by decide)) (rowbound 4) (norm_nonneg _) (sq_nonneg _))
       _ ≤ _ := by
            rw [←mul_add,←mul_add,mul_comm 632]
            exact mul_le_mul_of_nonneg_left total (sq_nonneg _)

theorem reference_derivative (s : ℕ) (t : ℝ) : HasDerivAt (reference s) (velocity s t) t := by
  have a := hasDerivAt_const t (row s A)
  have d := (hasDerivAt_id t).smul_const (row s D)
  have h := ((hasDerivAt_id t).fun_pow 2).smul_const (row s H)
  change HasDerivAt (fun z : ℝ => row s A + z • row s D + z^2 • row s H) _ _
  simpa [velocity] using (a.fun_add d).fun_add h

theorem at_zero (s : ℕ) : reference s 0 = pack s (coefficients A) (finite_square_summable s A) := by simp [reference,polynomial,row]

theorem at_tau : ref (1/32768:ℝ) = coefficients ProducedMode.reference := by
  change _ = coefficients (ThreeShear.polynomial A D H ProducedMode.tau)
  simp [ThreeShear.polynomial,coeff_merge,coeff_scale,ref,polynomial,ProducedMode.tau,add_assoc]

end
end Toromi.OpeningPolynomial
