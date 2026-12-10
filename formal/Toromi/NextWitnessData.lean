import Toromi.NextData
import Toromi.ThirdInput

namespace Toromi.NextWitness

def m : Wave := ⟨3,2,2⟩
def p : Wave := ⟨4,2,2⟩

def cosine (k : Wave) (a : ℚ) : Poly :=
  let v := ThreeShear.realVec 0 (a/2) (-a/2)
  [⟨k.neg,v⟩, ⟨k,v⟩]

def correction (b : Bool) := Sparse.merge (cosine CubicData.key (1/32)) (cosine p (if b then 1/8 else -1/8))
def offset (b : Bool) := Sparse.scale (ProducedMode.tau^4) (correction b)
def snapshot (b : Bool) := Sparse.merge (offset b) (CubicData.reference ProducedMode.tau)
def Y (v : Vec) := v.z.im-v.y.im
def readB (u v : Poly) := Y (leray m (coeff (convolution advect u v) m))
def tableWeight (p : Poly) := ∑ k ∈ (p.map Mode.k).toFinset,
  (2:ℚ)^ThreeShear.length₁ k * ThreeShear.mass (coeff p k)

set_option maxRecDepth 262144
set_option maxHeartbeats 64000000

theorem legal_rows (b : Bool) : isReal (snapshot b) = true ∧ isSolenoidal (snapshot b) = true ∧
    meanZero (snapshot b) = true := by cases b <;> decide +kernel

theorem budget (b : Bool) : tableWeight (snapshot b) ≤ 16 ∧
    Collision.hsq 0 (offset b) ≤ (391*ProducedMode.tau^4)^2 := by cases b <;> decide +kernel

theorem receiver_rows (b : Bool) : CubicData.read (coeff (snapshot b) CubicData.key) =
    ProducedMode.tau^4/32 ∧ coeff (snapshot b) m = Vec.zero := by cases b <;> decide +kernel

theorem initial_margin :
    (1/16+1/100)*ProducedMode.tau^4 < readB (snapshot true) (snapshot true) ∧
    readB (snapshot false) (snapshot false) < -(1/16+1/100)*ProducedMode.tau^4 := by decide +kernel

theorem opposite_rows :
    ProducedMode.tau^4/16 < readB (snapshot true) (snapshot true) ∧
    readB (snapshot false) (snapshot false) < -ProducedMode.tau^4/16 := by
  have pos : 0 < ProducedMode.tau^4 := by decide +kernel
  constructor <;> linarith only [initial_margin.1, initial_margin.2,pos]

end Toromi.NextWitness
