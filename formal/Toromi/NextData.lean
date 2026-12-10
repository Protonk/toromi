import Toromi.CubicResidualBounds
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin

namespace Toromi.NextData
open Sparse CubicData
def m : Wave := ⟨3,2,2⟩
def Y (v : Vec) : ℚ := v.z.im - v.y.im
def fDegree : ℕ → ℚ
  | 4 => 73/3456 | 5 => -191/3456 | 6 => 469/6912 | _ => 0

set_option maxRecDepth 131072
set_option maxHeartbeats 32000000
theorem empty_m (j : Fin 4) : coeff (jet j.val) m = Vec.zero := by
  fin_cases j <;> simp only [jet,cache2_eq,cache3_eq] <;> decide +kernel

theorem rate_layers (j : Fin 7) : Y (coeff (layer j.val) m) = fDegree j.val := by
  fin_cases j <;> simp only [layer,ordered,jet,at_merge,at_B,cache2_eq,cache3_eq] <;>
    decide +kernel
end Toromi.NextData
