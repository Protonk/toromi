import Toromi.NextWitness
import Toromi.CubicResidualBounds

namespace Toromi.CollectiveTrial
open Sparse

def k : Wave := ⟨4,2,2⟩
def axis : Wave := ⟨1,0,0⟩
def q : Wave := ⟨2,2,0⟩
def r : Wave := ⟨2,0,2⟩
def cosine (z : Wave) (x y c : ℚ) : Poly :=
  let v := ThreeShear.realVec (x/2) (y/2) (c/2)
  [⟨z.neg,v⟩,⟨z,v⟩]
def sign (b : Bool) : ℚ := if b then 1 else -1
def background := cosine axis 0 1 0
def complement (b : Bool) := merge (cosine q 0 0 1) (cosine r 0 (sign b) 0)
def seed (b : Bool) := merge background (complement b)
def jet (b : Bool) := ThreeShear.first 1 (seed b)
def R1 (b : Bool) := scale (-1) (merge (laplacian 1 (jet b)) (merge (B (seed b) (jet b)) (B (jet b) (seed b))))
def R2 (b : Bool) := scale (-1) (B (jet b) (jet b))
def shell (p : Poly) : Poly := p.filter (fun m => 16 ≤ m.k.sq && m.k.sq < 64)
def target (b : Bool) : Vec := ⟨⟨0,sign b/3⟩,⟨0,-sign b/3⟩,⟨0,-sign b/3⟩⟩

set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

theorem geometry (b : Bool) : isReal (seed b) = true ∧ isSolenoidal (seed b) = true ∧
    meanZero (seed b) = true ∧ isReal (jet b) = true ∧ isSolenoidal (jet b) = true ∧
    meanZero (jet b) = true := by cases b <;> decide +kernel

theorem initial_rows (b : Bool) : NextWitness.tableWeight (seed b) = 34 ∧
    Collision.hsq 0 (seed b) = 3/2 ∧ Collision.hsq 1 (seed b) = 17/2 ∧
    ProducedMode.majorant 1 (seed b) = 9 ∧ ProducedMode.majorant 1 (jet b) = 89 ∧
    Collision.hsq 0 (jet b) = 397/6 := by cases b <;> decide +kernel

theorem receiving_rows (b : Bool) : shell (seed b) = [] ∧
    shell (jet b) = [⟨k.neg,(target b).conj⟩,⟨k,target b⟩] ∧
    shell (merge (B background (complement b)) (B (complement b) background)) = [] ∧
    shell (B (complement b) (complement b)) = shell (jet b) ∧
    Collision.hsq 0 (shell (jet b)) = 2/3 := by cases b <;> decide +kernel

theorem defect_rows (b : Bool) : (jet b).length = 12 ∧ (R1 b).length = 28 ∧ (R2 b).length = 34 ∧
    meanZero (R1 b) = true ∧ meanZero (R2 b) = true ∧
    Collision.hsq 0 (R1 b) = 53541841/10098 ∧
    Collision.hsq 0 (R2 b) = 14038310482/4528953 := by cases b <;> decide +kernel

end Toromi.CollectiveTrial
