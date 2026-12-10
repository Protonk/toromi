import Toromi.Client.CubicLiterals
import Toromi.CubicResidualBounds

namespace Toromi.CubicBudget
open CubicLiterals
set_option maxRecDepth 131072

/-- Compare the full outer layer with its proved convolution, then test
whether the signed partition and the physical clock pay the stated margin. -/
def valid : Bool := decide (rho6 = CubicData.rows6 ∧
  rate[3]! = cubic_split.sum ∧
  5083*end_time ≤ (5/32 : ℚ))

end Toromi.CubicBudget
