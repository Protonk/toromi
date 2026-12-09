import Toromi.Client.SuccessorData

namespace Toromi.SuccessorTrial
open ProducedMode SuccessorData
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Run the particular mathematical obligation changed by the fixture. -/
def passes : Bool := match fault with
  | 0 => paid 0 center epsilon initial_l2
  | 1 => isReal center
  | 2 => decide (orderedReadings center = ordered)
  | 3 => paid 3 center radius initial_h3
  | 4 => decide (constantResidual center = residual)
  | _ => decide (interaction_duration = tau^3)

theorem refused : passes = false := by decide +kernel
#print axioms refused
end Toromi.SuccessorTrial
