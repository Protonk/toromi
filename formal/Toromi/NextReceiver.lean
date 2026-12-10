import Toromi.NextReceiverMargins
import Toromi.NextReceiverFlip
import Toromi.NextReferenceRate
import Toromi.NextDisplacement
import Toromi.NextReceiverDerivative
import Toromi.NextReceiverHeat

namespace Toromi.NextReceiver
open Sobolev PeriodicStability FixedReceiver SignedObservable SuccessorProcedure CubicReference Set
noncomputable section

theorem error (v : State) {t : ℝ} (ht : t ∈ Icc 0 endTime)
    (tube : l2 (v.val-ref t) ≤ 27*t^4) :
    |rate v.val - f t - linear v.val| ≤ 530*t^5 := by
  simpa only [linear_ref,sub_zero,reference_rate,f] using remainder v ht
    (ref_zero.symm ▸ NextEstimates.displacement ht) tube

/-- The incoming one-sided comparison suffices for the complete unmodified rate. -/
theorem fresh_lower (v : State) {t : ℝ} (ht : t ∈ Icc 0 endTime)
    (tube : l2 (v.val-ref t) ≤ 27*t^4)
    (incoming : 1151/16128*t^4 - 642*t^5 ≤ linear v.val) :
    t^4/20 ≤ rate v.val := lower_margin ht incoming (error v ht tube)

/-- The second incoming comparison bounds the complete rate after reversing ±n in the snapshot. -/
theorem flipped_upper (v : State) {t : ℝ} (ht : t ∈ Icc 0 endTime)
    (tube : l2 (v.val-ref t) ≤ 27*t^4)
    (incoming : linear (flip v.val) ≤ -(2875/48384)*t^4 + 642*t^5) :
    rate (flip v.val) ≤ -t^4/1024 := by
  have close : l2 ((flipped v).val-ref t) ≤ 27*t^4 := (flip_distance v.val t).trans_le tube
  exact upper_margin ht incoming (error (flipped v) ht close)

end
end Toromi.NextReceiver
