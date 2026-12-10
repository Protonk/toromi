import Toromi.CubicStep
import Toromi.CubicResidualBounds
import Toromi.Client.CubicAccept
namespace Toromi.CubicReview
open CubicData CubicLiterals
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

theorem jets : C0 = jet0 ∧ C1 = jet1 ∧ C2 = jet2 ∧ C3 = jet3 := by
  rw [cache2_eq,cache3_eq]
  decide +kernel

theorem low : residual 0 = rho0 ∧ residual 1 = rho1 ∧ residual 2 = rho2 := residual_zero

theorem three : residual 3 = rho3 := by
  rw [rows3_eq]
  decide +kernel

theorem four : residual 4 = rho4 := by
  rw [rows4_eq]
  decide +kernel

theorem five : residual 5 = rho5 := by
  rw [rows5_eq]
  decide +kernel

theorem six : residual 6 = rho6 := by
  rw [rows6_eq]
  decide +kernel

theorem rows (i j : Fin 4) : read (coeff (ordered i.val j.val) key) =
    ordered_rate[i.val*4+j.val]! := by
  rw [rate_rows]; revert i j; decide +kernel

theorem rates : rateCoefficients = rate ∧
    [ellReading,competitorReading,remainingReading] = cubic_split := by
  rw [rate_coefficients,cubic_routes.1,cubic_routes.2.1,cubic_routes.2.2.1]
  decide +kernel

theorem bounds : residual_ceilings = [781,631,1064,1306] ∧
    [tau,end_time,reference_size,gradient,defect,error,rate_error,rate_lower,rate_upper,
      velocity_lower,velocity_upper] =
    [ProducedMode.tau,horizon,5/4,5,782,391,5083,1/32,3/8,1/256,3/32] := by decide +kernel

/-- The client prices each legal clock from its time and mass, including the
terminal clock and clocks outside the three worked receipts. -/
theorem legal_duration (p : CubicStep.Clock) (_ok : CubicStep.legal p) :
    CubicStep.duration p = min (ProducedMode.tau / 4)
      (min (ProducedMode.tau + ProducedMode.tau^3 - p.time) (1 / (64 * p.mass^2))) := by
  rfl

end Toromi.CubicReview
