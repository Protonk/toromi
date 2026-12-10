import Toromi.CubicReference

namespace Toromi.CubicReference
open Sobolev PeriodicStability EndpointConversion CubicData OpeningPolynomial
open Set
noncomputable section

theorem end_small : endTime ≤ 1/32760 := by
  norm_num [endTime, SuccessorBudget.tau,SuccessorBudget.duration]

private theorem norm_polynomial {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {t : ℝ} (ht : 0 ≤ t) (a b c d : X) : ‖polynomial t a b c d‖ ≤
    ‖a‖ + t*‖b‖ + t^2*‖c‖ + t^3*‖d‖ := by
  unfold polynomial
  apply (norm_add_le ..).trans
  apply (add_le_add (norm_add_le ..) le_rfl).trans
  apply (add_le_add (add_le_add (norm_add_le ..) le_rfl) le_rfl).trans_eq
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, abs_of_nonneg (sq_nonneg t),
    abs_of_nonneg (pow_nonneg ht 3)]

private theorem gradient_majorant {t : ℝ} (ht : 0 ≤ t) :
    Summable (profile 1 (ref t)) ∧ (∑' k, profile 1 (ref t) k) ≤
    (ProducedMode.majorant 1 C0 : ℝ) + t*(ProducedMode.majorant 1 C1 : ℝ) +
      t^2*(ProducedMode.majorant 1 C2 : ℝ) + t^3*(ProducedMode.majorant 1 C3 : ℝ) := by
  let f (i : ℕ) := profile 1 (coefficients (jet i))
  have sh (i : ℕ) : Summable (f i) := (fourier_majorant 1 (jet i)).1
  let g (k : Lattice) := f 0 k + t*f 1 k + t^2*f 2 k + t^3*f 3 k
  have sg : Summable g := (((sh 0).add ((sh 1).mul_left t)).add ((sh 2).mul_left (t^2))).add ((sh 3).mul_left (t^3))
  have price (k : Lattice) : profile 1 (ref t) k ≤ g k := by
    have e := mul_le_mul_of_nonneg_left
      (norm_polynomial ht (coefficients C0 k) (coefficients C1 k) (coefficients C2 k) (coefficients C3 k))
      (norm_nonneg (vector k))
    change length k * _ ≤ _ at e
    change length k^1 * ‖polynomial t (coefficients C0 k) (coefficients C1 k) (coefficients C2 k) (coefficients C3 k)‖ ≤ _
    rw [pow_one]
    apply e.trans_eq
    simp only [g,f,profile,CubicData.jet,pow_one]
    change length k * (‖coefficients C0 k‖ + t*‖coefficients C1 k‖ + t^2*‖coefficients C2 k‖ + t^3*‖coefficients C3 k‖) =
      length k*‖coefficients C0 k‖ + t*(length k*‖coefficients C1 k‖) +
      t^2*(length k*‖coefficients C2 k‖) + t^3*(length k*‖coefficients C3 k‖)
    ring
  have nn (k : Lattice) : 0 ≤ profile 1 (ref t) k := mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
  have summ := Summable.of_nonneg_of_le nn price sg
  refine ⟨summ,(summ.tsum_le_tsum price sg).trans ?_⟩
  simp only [g,(((sh 0).add ((sh 1).mul_left t)).add ((sh 2).mul_left (t^2))).tsum_add ((sh 3).mul_left (t^3)),
    ((sh 0).add ((sh 1).mul_left t)).tsum_add ((sh 2).mul_left (t^2)),(sh 0).tsum_add ((sh 1).mul_left t),
    tsum_mul_left]
  exact add_le_add (add_le_add (add_le_add (fourier_majorant 1 C0).2
    (mul_le_mul_of_nonneg_left (fourier_majorant 1 C1).2 ht))
    (mul_le_mul_of_nonneg_left (fourier_majorant 1 C2).2 (sq_nonneg _)))
    (mul_le_mul_of_nonneg_left (fourier_majorant 1 C3).2 (pow_nonneg ht _))

theorem gradient {t : ℝ} (ht : t ∈ Icc 0 endTime) :
    Summable (profile 1 (ref t)) ∧ (∑' k, profile 1 (ref t) k) ≤ 5 := by
  obtain ⟨su,est⟩ := gradient_majorant ht.1
  obtain ⟨b0,b1,b2,b3⟩ := gradient_rows
  rw [b0,b1,b2,b3] at est
  refine ⟨su,est.trans ?_⟩
  push_cast
  calc _ ≤ 4+endTime*21+endTime^2*(163/2)+endTime^3*(4697/18) := by gcongr <;> first | exact ht.2 | exact ht.1
       _ ≤ _ := by norm_num [endTime,SuccessorBudget.tau,SuccessorBudget.duration]

theorem reference_size {t : ℝ} (ht : t ∈ Icc 0 endTime) : FixedReceiver.l2 (ref t) ≤ 5/4 := by
  have normrow (a : Poly) : ‖row 0 a‖ = totalSize (profile 0 (coefficients a)) := weighted_norm _ (fun _ => rfl)
  have h0 := finite_norm_sq 0 C0
  rw [←normrow,CubicData.horizon_budget.1] at h0
  norm_num at h0
  have a0 : ‖row 0 C0‖ ≤ 123/100 := by nlinarith only [h0,norm_nonneg (row 0 C0)]
  have r (a : Poly) : ‖row 0 a‖ ≤ (ProducedMode.majorant 0 a : ℝ) := (normrow a).trans_le
    (finite_majorant 0 a)
  have h1 := r C1
  have h2 := r C2
  have h3 := r C3
  obtain ⟨b1,b2,b3⟩ := mass_rows
  rw [b1] at h1
  rw [b2] at h2
  rw [b3] at h3
  push_cast at h1 h2 h3
  have same : FixedReceiver.l2 (ref t) = ‖reference 0 t‖ := by
    have eq : profile 0 (ref t) = fun k => ‖ref t k‖ := by funext k; simp [profile]
    simpa only [sizeAt,eq,FixedReceiver.l2] using (weighted_norm (reference 0 t) (reference_mode 0 t)).symm
  rw [same]
  have t0 := ht.1
  have end0 := t0.trans ht.2
  apply (norm_polynomial ht.1 (row 0 C0) (row 0 C1) (row 0 C2) (row 0 C3)).trans
  calc _ ≤ 123/100+endTime*10+endTime^2*29+endTime^3*(4171/54) := by gcongr <;> exact ht.2
       _ ≤ _ := by norm_num [endTime,SuccessorBudget.tau,SuccessorBudget.duration]

end
end Toromi.CubicReference
