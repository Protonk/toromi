import Toromi.NextWitnessData
import Toromi.CubicResidualBounds
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin

namespace Toromi.NextWitness.Shifted
open Sparse CubicData

/-- The two ordered products are priced separately. In the first order the
four-mode perturbation advects the cubic. -/
def orderedCross (b advects : Bool) (p : Poly) : Poly :=
  if advects then B (correction b) p else B p (correction b)

def mixed (b : Bool) (p : Poly) := merge (orderedCross b true p) (orderedCross b false p)

def mixedScale (b : Bool) : ℚ := 1/32 + if b then 1/8 else -1/8

def partnerDegree : ℕ → ℚ
  | 0 => 1 | 1 => -1 | 2 => 1/4 | 3 => 17/12 | _ => 0

set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

theorem correction_geometry (b : Bool) :
    isReal (correction b) = true ∧ isSolenoidal (correction b) = true ∧ meanZero (correction b) = true ∧
    B (correction b) (correction b) = [] ∧ Collision.hsq 0 (correction b) = 17/1024 ∧
    Collision.hsq 0 (Toromi.laplacian 1 (correction b)) = 585/64 ∧
    ProducedMode.majorant 1 (correction b) ≤ 3 := by cases b <;> decide +kernel

theorem cross_budget (b advects : Bool) (j : Fin 4) :
    ProducedMode.majorant 0 (orderedCross b advects (jet j.val)) ≤
      if j.val = 0 then (if advects then (3/5 : ℚ) else 3) else 100 := by
  cases b <;> cases advects <;> fin_cases j <;>
    simp only [jet,cache2_eq,cache3_eq] <;> decide +kernel

/-- The complete mixed rate at m and the retained real axial partner have
the same four coefficients after extracting the witness amplitude. -/
theorem mixed_read (b : Bool) (j : Fin 4) :
    NextData.Y (coeff (mixed b (jet j.val)) NextData.m) = mixedScale b * partnerDegree j.val := by
  cases b <;> fin_cases j <;>
    simp only [jet,cache2_eq,cache3_eq,mixed,orderedCross,if_true,Bool.false_eq_true,if_false,
      at_merge,at_B] <;> decide +kernel

end Toromi.NextWitness.Shifted
