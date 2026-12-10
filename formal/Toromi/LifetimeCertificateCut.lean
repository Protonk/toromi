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

theorem heat_distance (t : ℝ) :
    minusOne ((heatShear t).val-(shearState 0).val) = exp (-t) := by
  change minusOne (exp (-t) • coefficients shearTable - (0:ℝ) • coefficients shearTable) = _
  rw [zero_smul,sub_zero]
  have e : minusOne (exp (-t) • coefficients shearTable) = wiener (heatShear t).val := by
    apply tsum_congr
    intro k
    by_cases mem : wave k ∈ shearTable.map Mode.k
    · have support : ∀ l ∈ shearTable.map Mode.k, l.sq = 1 := by decide +kernel
      have hl := frequency_sq k
      rw [support _ mem] at hl
      have len : length k = 1 := by
        norm_cast at hl
        nlinarith [norm_nonneg (vector k),show 0 ≤ length k from norm_nonneg _]
      simp only [negativeRow,len,inv_one,one_mul]; rfl
    · change (length k)⁻¹ * ‖exp (-t) • coefficients shearTable k‖ = ‖exp (-t) • coefficients shearTable k‖
      simp [coefficients_zero _ _ (coeff_outside _ _ mem)]
  rw [e,heatShear,shear_mass,abs_of_pos (exp_pos _)]

theorem heat_actual : observable (heatShear 0) = exp (-(1:ℝ)/2) := by
  have dw := tendsto_exp_neg_atTop_nhds_zero
  have dG : Tendsto (fun t => observable (heatShear t)) atTop (𝓝 1) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun t => dist_nonneg)
    · intro t
      simpa only [Real.dist_eq,←shear_zero,heat_distance] using observable_lipschitz (heatShear t) (shearState 0)
    · simpa only [mul_zero] using dw.const_mul 3
  have dp : Tendsto (pathWeight (fun s => exp (-s))) atTop (𝓝 (exp (-(1:ℝ)/2))) := by
    rw [show pathWeight (fun s => exp (-s)) = fun t => exp (-(1-exp (-t)^2)/2) from funext heat_weight]
    simpa using ((((tendsto_const_nhds (x := (1:ℝ))).sub (dw.pow 2)).neg.div_const 2).rexp)
  have f := dp.mul dG
  simp only [mul_one] at f
  have h : Tendsto (fun _ : ℝ => observable (heatShear 0)) atTop (𝓝 (exp (-(1:ℝ)/2))) :=
    f.congr' (eventually_atTop.2 ⟨0,fun _ ht => (heat_segment ht).symm⟩)
  exact tendsto_nhds_unique tendsto_const_nhds h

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
