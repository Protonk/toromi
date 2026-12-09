import Toromi.ProducedMode

namespace Toromi.ObservableRows
open ProducedMode ThreeShear

def a := ThreeShear.input 2
def j := first 1 a
def h := Sparse.scale (1/2) (second 1 a j)

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- Ordered rows of the entire projected quadratic field, before collecting time powers. -/
theorem rows :
    readB a a = 0 ∧ readB a j = 0 ∧ readB a h = 1/4 ∧
    readB j a = 0 ∧ readB j j = -1/8 ∧ readB j h = 0 ∧
    readB h a = 1/16 ∧ readB h j = 9/16 ∧ readB h h = -147/128 := by decide +kernel

/-- At order two the three untagged products are 0, −1/8, +1/8. -/
theorem quadratic_split :
    readB a (pairPart h) = 1/4 ∧ readB (pairPart h) a = -1/16 ∧
    readB a (remainder h) = 0 ∧ readB j j = -1/8 ∧ readB (remainder h) a = 1/8 ∧
    pairPart a = [] ∧ pairPart j = [] := by decide +kernel

theorem reference_data :
    coeff a outputKey = Vec.zero ∧ coeff j outputKey = Vec.zero ∧ coeff h outputKey = Vec.zero ∧
    Collision.hsq 0 a = 3/2 ∧ majorant 0 j = 10 ∧ majorant 0 h = 29 ∧
    majorant 1 j = 21 ∧ majorant 1 h = 163/2 ∧
    [a,j,h].all (fun p => p.all (fun m => decide (0 < length₁ m.k))) = true := by decide +kernel

def d := tau^3
def baseline := d/192
def third : Wave := ⟨2,2,2⟩
def thirdRead (v : Vec) := v.y.re-v.z.re
def thirdB (u v : Poly) := thirdRead (leray third (coeff (convolution advect u v) third))
theorem thirdB_spec (u v : Poly) : thirdB u v = thirdRead (coeff (Sparse.B u v) third) :=
  congrArg thirdRead (Sparse.at_B u v third).symm

def pair (positive : Bool) : Poly :=
  let z := if positive then 60*d else -60*d
  let y := z+baseline
  let v : Vec := ⟨⟨0,-2*(y+z)⟩,⟨0,y⟩,⟨0,z⟩⟩
  [⟨outputKey,v⟩,⟨outputKey.neg,v.conj⟩]

def candidate (b : Bool) := Sparse.merge (pair b) reference

theorem third_reference : thirdB reference reference = 3*tau^4/16 ∧
    coeff reference ⟨1,0,0⟩ = realVec 0 ((1-tau/2)^2/2) 0 ∧
    coeff reference ⟨3,4,4⟩ = Vec.zero := by decide +kernel

theorem third_routes (b : Bool) :
    let p := pair b
    let z := (coeff p outputKey).z.im
    let A := (1-tau/2)^2/2
    thirdB p reference = A*(coeff p outputKey).x.im ∧
    thirdB reference p = 2*A*baseline ∧ thirdB p p = 0 ∧
    thirdB (candidate b) (candidate b) = 3*tau^4/16-4*A*z ∧
    ProducedMode.read (coeff (candidate b) outputKey) = baseline := by cases b <;> decide +kernel

theorem third_opposed : thirdB (candidate true) (candidate true)/d = -64422540303/536870912 ∧
    thirdB (candidate false) (candidate false)/d = 64422546447/536870912 := by decide +kernel

theorem witness_bounds (b : Bool) :
    let w := candidate b
    isReal w = true ∧ isSolenoidal w = true ∧ meanZero w = true ∧
    Collision.hsq 0 (pair b) ≤ epsilon^2 ∧ Collision.hsq 0 w ≤ 3/2 ∧
    majorant 1 w ≤ 5 ∧ Collision.hsq 0 (constantResidual w) ≤ 16 := by cases b <;> decide +kernel

/-- The negative vertical imaginary component, tested with a transverse polarization. -/
def vertical (v : Vec) := (2*v.x.im+4*v.y.im-5*v.z.im)/9
def verticalB (u v : Poly) := vertical (leray outputKey (coeff (convolution advect u v) outputKey))
theorem verticalB_spec (u v : Poly) : verticalB u v = vertical (coeff (Sparse.B u v) outputKey) :=
  congrArg vertical (Sparse.at_B u v outputKey).symm

theorem vertical_rows :
    verticalB a a = 0 ∧ verticalB a j = 0 ∧ verticalB a h = 5/24 ∧
    verticalB j a = 0 ∧ verticalB j j = -1/72 ∧ verticalB j h = -25/72 ∧
    verticalB h a = 1/48 ∧ verticalB h j = 31/144 ∧ verticalB h h = -91/1152 := by decide +kernel

end Toromi.ObservableRows
