import Toromi.LifetimeCertificateCut

namespace Toromi.Lifetime.Scaling
open Certificate Real
noncomputable section

/-- Page four's jump, restarted from its actual half-amplitude datum. -/
theorem half_amplitude_observable : observable (heatShear (log 2)) = exp (-(1:ℝ)/8) := by
  have r := heat_segment (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have half : exp (-log 2) = 1/2 := by rw [exp_neg,exp_log (by norm_num)]; ring
  rw [heat_actual,heat_weight,half] at r
  apply mul_left_cancel₀ (exp_pos (-(1-(1/2:ℝ)^2)/2)).ne'
  rw [←r,←exp_add]
  congr 1; ring

end
end Toromi.Lifetime.Scaling
