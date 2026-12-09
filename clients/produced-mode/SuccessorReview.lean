import Toromi.Client.SuccessorData

namespace Toromi.SuccessorReview
open ProducedMode SuccessorData
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem accepted : accepts center residual ordered initial_l2 initial_h3 = true := by decide +kernel

theorem clock_and_readings :
    [clock, interaction_duration, existence_duration, weighted_bound, gain_per_time, tagged_rate_floor] =
      [tau, tau^3, 2*tau, 16, tau^2/64, tau^2/10] ∧
    first_signed = [tau^2/8-epsilon, tau^2/8+epsilon] := by decide +kernel

theorem fields : center = reference ∧ orderedReadings center = ordered ∧
    estimators center residual ∧ constantResidual center = residual := accepted_fields accepted

theorem budgets : initial_l2 = epsilon ∧ initial_h3 = radius := accepted_budgets accepted

theorem residual_at (k : Wave) : coeff residual k = (coeff (rhs 1 center) k).scale (-1) := by
  rw [← fields.2.2.2, residual_coeff]

theorem rows : center.length = 38 ∧ residual.length = 202 := by decide +kernel

end Toromi.SuccessorReview
