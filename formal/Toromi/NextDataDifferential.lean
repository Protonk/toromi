import Toromi.NextDataTest

namespace Toromi.NextData
open Sparse CubicData

set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

/-- Direct polarization of the full nonlinear reading at the original shear.
The two orders of the native projected bilinear map are evaluated independently
of the transverse weak test. -/
def differential (v : Poly) : ℚ :=
  Y (coeff (B C0 v) m) + Y (coeff (B v C0) m)

theorem differential_jet (j : Fin 4) :
    differential (jet j.val) = pairing w (jet j.val) := by
  fin_cases j <;> simp only [differential,jet,at_B,cache2_eq,cache3_eq] <;> decide +kernel

theorem differential_residual (j : Fin 7) :
    differential (residual j.val) = pairing w (residual j.val) := by
  fin_cases j <;> simp only [differential,at_B,residual_zero.1,residual_zero.2.1,
    residual_zero.2.2,rows3_eq,rows4_eq,rows5_eq,rows6_eq] <;> decide +kernel

theorem differential_cosines (k : Wave) (hk : k = key ∨ k = ⟨4,2,2⟩) :
    let v := Collision.pair k (ThreeShear.realVec 0 (1/2) (-1/2))
    differential v = pairing w v := by
  rcases hk with rfl | rfl <;> decide +kernel

end Toromi.NextData
