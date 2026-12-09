import Toromi.Collision
import Toromi.HeatHandoff

namespace Toromi.ContinueReview
open Collision HeatHandoff

/-- Use the actual discarded harmonic and the incoming record's switch radius. -/
def pays (offered : ℚ) : Bool :=
  let prior := opening.radius + 512*durationQ opening
  decide (prior ≤ offered ∧ hsq 3 removed ≤ (offered-prior)^2)

theorem switch_review :
    pays (advance opening).radius = true ∧
    pays (opening.radius + 512*durationQ opening) = false := by decide +kernel

end Toromi.ContinueReview
