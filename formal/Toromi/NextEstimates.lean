import Toromi.NextDisplacement
import Toromi.NextDataParseval

namespace Toromi.NextEstimates
open Sobolev PeriodicStability EndpointConversion CubicData CubicReference
open OpeningPolynomial (row)
open FixedReceiver SuccessorProcedure Set
noncomputable section

private theorem unweighted_row_bound (a : Poly) (q : ℚ) (hq : 0 ≤ q)
    (h : Collision.hsq 0 a ≤ q^2) : ‖PeriodicL2.unweight (row 3 a)‖ ≤ (q : ℝ) := by
  apply le_trans _ (row_bound a q hq h)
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

/-- Squaring the full residual rows before summation prices the same cubic. -/
theorem residual_bound {t : ℝ} (time : t ∈ Icc 0 endTime) :
    ‖PeriodicL2.unweight (CubicReference.residual 3 t)‖ ≤ 106*t^3 := by
  let v (i : ℕ) := PeriodicL2.unweight (row 3 (CubicData.residual i))
  obtain ⟨h3,h4,h5,h6⟩ := NextData.residual_hsq
  have b3 : ‖v 3‖ ≤ 105 := by exact_mod_cast unweighted_row_bound _ _ (by decide) h3
  have b4 : ‖v 4‖ ≤ 64 := by exact_mod_cast unweighted_row_bound _ _ (by decide) h4
  have b5 : ‖v 5‖ ≤ 95 := by exact_mod_cast unweighted_row_bound _ _ (by decide) h5
  have b6 : ‖v 6‖ ≤ 100 := by exact_mod_cast unweighted_row_bound _ _ (by decide) h6
  simp only [CubicReference.residual,map_add,map_smul]
  change ‖t^3 • v 3 + t^4 • v 4 + t^5 • v 5 + t^6 • v 6‖ ≤ _
  apply (norm_add_le ..).trans
  apply (add_le_add (norm_add_le ..) le_rfl).trans
  apply (add_le_add (add_le_add (norm_add_le ..) le_rfl) le_rfl).trans
  simp only [norm_smul, Real.norm_eq_abs,abs_of_nonneg (pow_nonneg time.1 _)]
  have small := time.2.trans end_small
  have q : 105+64*t+95*t^2+100*t^3 ≤ (106:ℝ) := by
    linarith only [small,pow_le_pow_left₀ time.1 small 2,pow_le_pow_left₀ time.1 small 3]
  calc _ ≤ t^3*105+t^4*64+t^5*95+t^6*100 := by
         exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b3 (pow_nonneg time.1 _))
           (mul_le_mul_of_nonneg_left b4 (pow_nonneg time.1 _)))
           (mul_le_mul_of_nonneg_left b5 (pow_nonneg time.1 _))) (mul_le_mul_of_nonneg_left b6 (pow_nonneg time.1 _))
       _ = (105+64*t+95*t^2+100*t^3)*t^3 := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right q (pow_nonneg time.1 _)

/-- The narrower tube is available to a fresh flow only from a matching incoming bound. -/
theorem shifted {v : State} {b h : ℝ} (b0 : 0 ≤ b) (h0 : 0 ≤ h) (window : b+h ≤ endTime)
    (life : before (PeriodicIVP.flow.limit v) h) (close : l2 (v.val-ref b) ≤ 27*b^4) :
    l2 ((PeriodicIVP.flow.value v h).val-ref (b+h)) ≤ 27*(b+h)^4 :=
  CubicFlow.shifted_quartic v b0 h0 window life (by norm_num) (fun time => residual_bound time)
    (by linarith [window.trans end_small]) close

theorem original {t : ℝ} (time : t ∈ Icc 0 endTime) :
    l2 ((DoubledShear.u t).val-ref t) ≤ 27*t^4 := by
  have init : l2 (SameSolution.original.val-ref 0) ≤ 27*(0:ℝ)^4 := by
    rw [show SameSolution.original.val = ref 0 from ref_zero.symm,sub_self]
    simp [l2,totalSize]
  simpa only [zero_add,DoubledShear.u] using
    shifted (v := SameSolution.original) (le_refl 0) time.1 (by simpa using time.2)
      (CubicFlow.original_life time.2) init

end
end Toromi.NextEstimates
