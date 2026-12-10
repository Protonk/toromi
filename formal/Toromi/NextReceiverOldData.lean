import Toromi.NextWitnessData

namespace Toromi.NextReceiver.Old
open Sparse
def amplitude (pos : Bool) := (if pos then 1 else -1 : ℚ)*ProducedMode.tau^4/32
def offset (pos : Bool) := NextWitness.cosine CubicData.key (amplitude pos)
def snapshot (pos : Bool) := merge (offset pos) (CubicData.reference ProducedMode.tau)

set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

theorem checks (pos : Bool) :
    isReal (snapshot pos) = true ∧ isSolenoidal (snapshot pos) = true ∧ meanZero (snapshot pos) = true ∧
    NextWitness.tableWeight (snapshot pos) ≤ 16 ∧
    Collision.hsq 0 (offset pos) ≤ (391*ProducedMode.tau^4)^2 := by
  cases pos <;> decide +kernel

theorem pair_rows (pos : Bool) :
    coeff (offset pos) CubicData.key = ThreeShear.realVec 0 (amplitude pos/2) (-(amplitude pos)/2) ∧
    coeff (offset pos) CubicData.key.neg = ThreeShear.realVec 0 (amplitude pos/2) (-(amplitude pos)/2) := by
  cases pos <;> decide +kernel

end Toromi.NextReceiver.Old
