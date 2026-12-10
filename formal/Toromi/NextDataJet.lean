import Toromi.NextDataBounds

namespace Toromi.NextData
open CubicData

set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

theorem jet_hsq :
    Collision.hsq 0 C0 ≤ (123/100)^2 ∧ Collision.hsq 0 C1 ≤ (649/200)^2 ∧
    Collision.hsq 0 C2 ≤ 8^2 ∧ Collision.hsq 0 C3 ≤ 15^2 := by
  rw [cache2_eq,cache3_eq]
  decide +kernel

end Toromi.NextData
