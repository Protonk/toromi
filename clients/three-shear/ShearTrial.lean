import Toromi.Client.ShearData
namespace Toromi.ShearTrial
open ShearData ThreeShear Sparse
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Each branch is an arithmetic obligation of the positive client. -/
def passes : Bool := match fault with
  | 0 | 1 => decide (second 1 doubled_input doubled_j1 = doubled_j2)
  | 2 => decide (coeff (scale (1/2) doubled_j2) (target 2) = doubled_quadratic)
  | 3 => decide (residual doubled_input doubled_j1 (scale (1/2) doubled_j2) 4 = rho4)
  | _ => decide (32*r*tau ≤ 3)

theorem refused : passes = false := by decide +kernel
#print axioms refused
end Toromi.ShearTrial
