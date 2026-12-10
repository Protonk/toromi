import Toromi.CubicResidualBounds

namespace Toromi.NextData
open Sparse CubicData
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

/-- Squared Parseval sums over the distinct signed rows of the finite jet and residual. -/
def rowSquare (a : Poly) : ℚ := (a.map (fun x => x.v.absSq)).sum
theorem residual_squares :
    rowSquare (residual 3) ≤ 105^2 ∧ rowSquare (residual 4) ≤ 64^2 ∧
    rowSquare (residual 5) ≤ 95^2 ∧ rowSquare (residual 6) ≤ 100^2 := by
  rw [rows3_eq,rows4_eq,rows5_eq,rows6_eq]
  decide +kernel

end Toromi.NextData
