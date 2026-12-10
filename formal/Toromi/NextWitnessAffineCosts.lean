import Toromi.NextWitnessAffineTables
import Toromi.NextWitness

namespace Toromi.NextWitness.Affine
open Sobolev PeriodicStability EndpointConversion OpeningPolynomial PeriodicL2 FixedReceiver SuccessorBudget
noncomputable section

private theorem base_modes : coefficients base = CubicReference.ref tau := by
  have t : (ProducedMode.tau : ℝ) = tau := by norm_num [ProducedMode.tau,tau]
  simp only [base,CubicData.reference,coeff_merge,coeff_scale,Rat.cast_pow,t,
    CubicReference.ref,CubicReference.polynomial]
  abel

private theorem velocity_modes (k : Lattice) : row 3 J k = CubicReference.velocity 3 tau k := by
  have t : (ProducedMode.tau : ℝ) = tau := by norm_num [ProducedMode.tau,tau]
  change length k^3 • coefficients J k = length k^3 • coefficients CubicData.C1 k +
    (2*tau) • (length k^3 • coefficients CubicData.C2 k) +
    (3*tau^2) • (length k^3 • coefficients CubicData.C3 k)
  simp only [J,coeff_merge,coeff_scale,Pi.add_apply,Pi.smul_apply,Rat.cast_pow,Rat.cast_mul,Rat.cast_ofNat,t]
  module

private theorem extra_eq (b : Bool) (k : Lattice) : vectorField 1 (coefficients (snapshot b)) k =
    vectorField 1 (coefficients base) k + coefficients (extra b) k := by
  have conv (p q : Poly) : converges (coefficients p) (coefficients q) := fun j => (FiniteEvolution.ordered_sum p q j).summable
  have add := subtract_vector_fields _ _ (conv base base) (conv base (offset b))
    (conv (offset b) base) (conv (offset b) (offset b)) k
  have eq : coefficients (snapshot b) = coefficients base + coefficients (offset b) := by
    rw [snapshot,coeff_merge,add_comm]; rfl
  simp only [eq,vectorField,one_smul,extra,coeff_merge,coeff_lap,Pi.add_apply,FiniteEvolution.bilinear,
    PeriodicStability.laplacian,smul_add]
  rw [show bilinear (coefficients base+coefficients (offset b)) (coefficients base+coefficients (offset b)) k =
      _ from eq_add_of_sub_eq add]
  abel

private theorem constant_residual (b : Bool) : row 3 (R0 (snapshot b)) =
    CubicReference.residual 3 tau - row 3 (extra b) := by
  apply lp.ext
  funext k
  have base := CubicReference.residue_equation tau k
  rw [←velocity_modes,←base_modes] at base
  change length k^3 • coefficients J k = length k^3 • vectorField 1 (coefficients Affine.base) k + _ at base
  change length k^3 • coefficients (R0 (snapshot b)) k =
    CubicReference.residual 3 tau k - length k^3 • coefficients (extra b) k
  simp only [R0,coeff_merge,coeff_scale,Pi.add_apply,Pi.neg_apply,smul_add,Rat.cast_neg,
    Rat.cast_one,neg_one_smul,smul_neg,FiniteEvolution.rhs,extra_eq,base]
  abel

private theorem row_merge (p q : Poly) : row 3 (Sparse.merge p q) = row 3 p + row 3 q := by
  apply lp.ext; funext k
  change length k^3 • coefficients (Sparse.merge p q) k = length k^3 • coefficients p k + length k^3 • coefficients q k
  simp only [coeff_merge,Pi.add_apply,smul_add]

private theorem row_neg (p : Poly) : row 3 (Sparse.scale (-1) p) = -row 3 p := by
  apply lp.ext; funext k
  change length k^3 • coefficients (Sparse.scale (-1) p) k = -(length k^3 • coefficients p k)
  simp [coeff_scale]

private theorem unweight_le_two (p : Poly) : ‖unweight (row 3 p)‖ ≤ sizeAt 2 (coefficients p) := by
  rw [←weighted_norm (row 2 p) (fun _ => rfl)]
  apply lp.norm_mono (by norm_num : (2:ENNReal) ≠ 0)
  intro k
  by_cases hk : k=0
  · subst k
    change ‖PeriodicL2.unweight (row 3 p) 0‖ ≤ _
    rw [unweight_apply]
    change ‖_ • (length 0^3 • coefficients p 0)‖ ≤ _
    simp [length,vector,EuclideanSpace.norm_eq,Fin.sum_univ_three]
  · rw [unweight_nonzero hk (a := coefficients p) rfl]
    change ‖coefficients p k‖ ≤ ‖length k^2 • coefficients p k‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (frequency_gap hk))

private theorem lap_norm (p : Poly) : ‖unweight (row 3 (Toromi.laplacian 1 p))‖ = sizeAt 2 (coefficients p) := by
  have zero : coefficients (Toromi.laplacian 1 p) 0 = 0 := by
    simp [coeff_lap,PeriodicStability.laplacian,length,vector,EuclideanSpace.norm_eq,Fin.sum_univ_three]
  rw [unweight_norm zero (fun _ => rfl),sizeAt]
  apply congrArg totalSize
  funext k
  simp [coeff_lap,PeriodicStability.laplacian,profile,norm_smul]

private theorem size_from_table {s : ℕ} (p : Poly) (a : ℚ) (ha : 0 ≤ a)
    (h : Collision.hsq s p ≤ a^2) : sizeAt s (coefficients p) ≤ (a:ℝ) := by
  apply le_of_sq_le_sq _ (by exact_mod_cast ha)
  rw [sizeAt,finite_norm_sq]
  exact_mod_cast h

private theorem product_bound (p q : Poly) (hp : admissible (coefficients p))
    (hq : admissible (coefficients q)) :
    ‖unweight (row 3 (Sparse.B p q))‖ ≤ 64*sizeAt 3 (coefficients p)*sizeAt 3 (coefficients q) := by
  have e := unweight_le_two (Sparse.B p q)
  rw [coeff_B] at e
  exact e.trans (LocalH3.bilinear_h2 hp.1 hq.1 hp.2.2 (finite_square_summable 3 _) (finite_square_summable 3 _)).2

/-- The large full-field convolutions in the linear and quadratic elapsed-time
terms are bounded by the general Sobolev product estimate. Only the four-mode
correction to the already certified cubic defect needs a finite contraction. -/
theorem residual_costs (b : Bool) :
    ‖unweight (row 3 (R0 (snapshot b)))‖ ≤ 1/10^9 ∧
    ‖unweight (row 3 (R1 (snapshot b)))‖ ≤ 20000 ∧ ‖unweight (row 3 R2)‖ ≤ 44000 := by
  have hv := size_from_table (snapshot b) 6 (by norm_num) (size_bounds b).1
  have hj := size_from_table J 26 (by norm_num) (size_bounds b).2.1
  have hl := (lap_norm J).trans_le (size_from_table J 13 (by norm_num) (size_bounds b).2.2)
  have jlegal := FiniteEvolution.admissible _ legalJ.1 legalJ.2.1 legalJ.2.2
  have vj := product_bound (snapshot b) J (state b).property.1 jlegal
  have jv := product_bound J (snapshot b) jlegal (state b).property.1
  have jj := product_bound J J jlegal jlegal
  norm_num at hv hj hl
  have pay {a d A D : ℝ} (a0 : 0 ≤ a) (d0 : 0 ≤ d) (p : a ≤ A) (q : d ≤ D) : 64*a*d ≤ 64*A*D :=
    mul_le_mul (mul_le_mul_of_nonneg_left p (by norm_num)) q d0 (mul_nonneg (by norm_num) (a0.trans p))
  refine ⟨?_,?_,?_⟩
  · rw [constant_residual,map_sub]
    apply (norm_sub_le ..).trans
    have r := CubicReference.residue_bound (t := tau) ⟨by norm_num [tau], by norm_num [tau,CubicReference.endTime,duration]⟩
    have x := (unweight_row (extra b)).trans ((Rat.cast_le (K := ℝ)).mpr (extra_bound b))
    push_cast at x
    exact (add_le_add r x).trans (by norm_num [tau])
  · simp only [R1,row_neg,row_merge,map_neg,map_add,norm_neg]
    apply (norm_add_le ..).trans
    apply (add_le_add hl (norm_add_le ..)).trans
    apply (add_le_add le_rfl (add_le_add (vj.trans (pay (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hv hj))
      (jv.trans (pay (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hj hv)))).trans
    norm_num
  · simp only [R2,row_neg,map_neg,norm_neg]
    exact (jj.trans (pay (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hj hj)).trans (by norm_num)

end
end Toromi.NextWitness.Affine
