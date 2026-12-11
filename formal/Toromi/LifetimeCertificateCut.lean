import Toromi.LifetimeCertificateShear

namespace Toromi.Lifetime.Certificate
open Sobolev PeriodicStability EndpointConversion GlobalControl SuccessorProcedure Real Set Filter
open scoped Topology
noncomputable section

theorem heat_weight (t : ℝ) :
    pathWeight (fun s => exp (-s)) t = exp (-(1-exp (-t)^2)/2) := by
  have h (s : ℝ) : (exp (-s))^2 = exp ((-2)*s) := by rw [←exp_nat_mul]; congr 1; push_cast; ring
  unfold pathWeight
  simp_rw [h]
  rw [intervalIntegral.integral_comp_mul_left exp (by norm_num : (-2:ℝ) ≠ 0),integral_exp]
  simp only [mul_zero,exp_zero,smul_eq_mul]
  congr 1
  ring

theorem shear_zero : observable (shearState 0) = 1 := by
  have hz : (shearState 0).val = coefficients ([] : Poly) := by
    funext k
    change (0:ℝ) • coefficients shearTable k = _
    rw [coefficients_zero ([] : Poly) k rfl,zero_smul]
  have h := finite_terminal [] _ hz (M := 0) (by norm_num [ProducedMode.majorant,ThreeShear.bound]) (by norm_num)
  exact le_antisymm (G_le_one _) (by simpa using h)

theorem shear_distance (r : ℝ) : minusOne (shearState r).val = |r| := by
  suffices minusOne (shearState r).val = wiener (shearState r).val by rw [this,shear_mass]
  apply tsum_congr
  intro k
  by_cases mem : wave k ∈ shearTable.map Mode.k
  · have support : ∀ l ∈ shearTable.map Mode.k, l.sq = 1 := by decide +kernel
    have hl := frequency_sq k
    rw [support _ mem] at hl
    have len : length k = 1 := by
      norm_cast at hl
      nlinarith [norm_nonneg (vector k),show 0 ≤ length k from norm_nonneg _]
    simp only [negativeRow,len,inv_one,one_mul]
  · change (length k)⁻¹ * ‖r • coefficients shearTable k‖ = ‖r • coefficients shearTable k‖
    simp [coefficients_zero _ _ (coeff_outside _ _ mem)]

theorem heat_distance (t : ℝ) :
    minusOne ((heatShear t).val-(shearState 0).val) = exp (-t) := by
  have hz : (shearState 0).val = 0 := zero_smul ℝ _
  rw [hz,sub_zero,heatShear,shear_distance,abs_of_pos (exp_pos _)]

/-- The exact observable of a real cosine shear of arbitrary signed amplitude. -/
theorem shear_observable (A : ℝ) : observable (shearState A) = exp (-A^2/2) := by
  have dw := tendsto_exp_neg_atTop_nhds_zero
  have dG : Tendsto (fun t => observable (shearState (A * exp (-t)))) atTop (𝓝 1) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg)
    · intro t
      have lip := observable_lipschitz (shearState (A * exp (-t))) (shearState 0)
      have hz : (shearState 0).val = 0 := zero_smul ℝ _
      simpa only [Real.dist_eq, shear_zero, hz, sub_zero, shear_distance, abs_mul,
        abs_of_pos (exp_pos _)] using lip
    · simpa only [mul_zero] using (dw.const_mul |A|).const_mul 3
  have wt (t : ℝ) : pathWeight (fun s => |A| * exp (-s)) t =
      exp (A^2 * (-(1-exp (-t)^2)/2)) := by
    have h := Real.exp_injective (heat_weight t)
    unfold pathWeight at *
    simp_rw [mul_pow, sq_abs]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    linarith only [congrArg (fun x : ℝ => A^2 * x) h]
  have dp : Tendsto (pathWeight (fun s => |A| * exp (-s))) atTop (𝓝 (exp (-A^2/2))) := by
    simp_rw [show pathWeight (fun s => |A| * exp (-s)) = _ from funext wt]
    convert! ((((tendsto_const_nhds (x := (1:ℝ))).sub (dw.pow 2)).neg.div_const 2).const_mul (A^2)).rexp using 1
    norm_num
    ring
  have f := dp.mul dG
  simp only [mul_one] at f
  exact tendsto_nhds_unique tendsto_const_nhds
    (f.congr' (eventually_atTop.2 ⟨0,fun _ ht => (shear_segment A ht).symm⟩))

theorem heat_actual : observable (heatShear 0) = exp (-(1:ℝ)/2) := by
  simpa [heatShear] using shear_observable 1

/-- At the cut with half the initial amplitude, the free-jump prediction is
strictly above the actual answer. The price multiplies the jump by its prefix weight. -/
theorem cut_rejoin :
    observable (heatShear 0) < pathWeight (fun s => exp (-s)) (log 2) ∧
    |observable (heatShear 0)-pathWeight (fun s => exp (-s)) (log 2)| ≤
      pathWeight (fun s => exp (-s)) (log 2)*(3/2) := by
  have a : exp (-(log 2)) = 1/2 := by rw [exp_neg,exp_log (by norm_num)]; ring
  constructor
  · rw [heat_actual,heat_weight,a]
    apply exp_lt_exp.mpr; norm_num
  · have seg := heat_segment (show 0 ≤ log 2 from log_nonneg (by norm_num))
    have lip := observable_lipschitz (heatShear (log 2)) (shearState 0)
    rw [shear_zero,heat_distance,a] at lip
    rw [seg,←mul_sub_one,abs_mul,abs_of_pos (pathWeight_pos _ _)]
    apply mul_le_mul_of_nonneg_left _ (pathWeight_pos _ _).le
    linarith

end
end Toromi.Lifetime.Certificate
