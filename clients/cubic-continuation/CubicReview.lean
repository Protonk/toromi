import Toromi.NextHandoff
import Toromi.NextWitnessSpectrum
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

namespace Toromi.CubicReview
open NextReceiver SuccessorProcedure Set

/-- Bind the original result to the normalized spatial coefficients, including the
sine orientation, the comparison flip, and both numeric margins. -/
theorem next_original {t : ℝ} (time : t ∈ Icc 0 CubicReference.endTime) :
    t^4/20 ≤ rate (DoubledShear.u t).val ∧
    rate (flip (DoubledShear.u t).val) ≤ -t^4/1024 ∧
    t^5/200 ≤ (DoubledShear.coefficient t 2 m-DoubledShear.coefficient t 1 m).im := by
  have out := NextHandoff.original time
  exact ⟨out.rate_lower,out.flip_upper,by simpa only [DoubledShear.coefficient_eq,Y_eq] using out.reading⟩

/-- A fresh state needs its overlay at b. The gain is relative to the heat of
the received reading, even when its absolute value is unknown. -/
theorem next_increment {b h M : ℝ} {v : State} (old : CubicHandoff.Enclosure b M v)
    (tube : FixedReceiver.l2 (v.val-CubicReference.ref b) ≤ 27*b^4)
    (lower : 1151/16128*b^4-642*b^5 ≤ linear v.val)
    (b0 : 0 ≤ b) (m0 : 0 < M) (h0 : 0 ≤ h) (stop : b+h ≤ CubicReference.endTime)
    (cap : h ≤ 1/(64*M^2)) :
    ((b+h)^5-b^5)/200 ≤ Y ((PeriodicIVP.flow.value v h).val m) -
      Real.exp (-17*h)*Y (v.val m) := by
  have out := (NextHandoff.advance old ⟨tube,lower⟩ b0 m0 h0 stop cap).2 h ⟨h0,le_rfl⟩
  exact out.2.heat_relative

/-- The whole old coefficient, spectrum, old work, incoming m coefficient and
reference distance agree. The new complete nonlinear rate still has either sign. -/
theorem next_split : ∃ v w : State,
    CubicHandoff.Enclosure SuccessorBudget.tau 16 v ∧ CubicHandoff.Enclosure SuccessorBudget.tau 16 w ∧
    v.val ThirdInput.n = w.val ThirdInput.n ∧ v.val m = 0 ∧ w.val m = 0 ∧
    (∀ k, ‖v.val k‖ = ‖w.val k‖) ∧ ThirdInput.rateAt v.val = ThirdInput.rateAt w.val ∧
    FixedReceiver.l2 (v.val-CubicReference.ref SuccessorBudget.tau)^2 =
      FixedReceiver.l2 (w.val-CubicReference.ref SuccessorBudget.tau)^2 ∧
    SuccessorBudget.tau^4/16 < rate v.val ∧ rate w.val < -SuccessorBudget.tau^4/16 := by
  have at0 (b : Bool) : Y (PeriodicStability.vectorField 1 (NextWitness.state b).val m) =
      rate (NextWitness.state b).val := by
    simp only [PeriodicStability.vectorField,PeriodicStability.laplacian,NextWitness.empty_receiver,
      smul_zero,zero_add,rate]
  have opp := NextWitness.opposite
  rw [at0,at0] at opp
  exact ⟨_,_,NextWitness.receives true,NextWitness.receives false,NextWitness.full_old_coefficient,
    NextWitness.empty_receiver true,NextWitness.empty_receiver false,NextWitness.spectrum,NextWitness.old_rate,
    (NextWitness.tight_inputs true).2.1.trans (NextWitness.tight_inputs false).2.1.symm,opp⟩

end Toromi.CubicReview
