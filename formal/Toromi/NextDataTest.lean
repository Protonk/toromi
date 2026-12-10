import Toromi.NextData
import Toromi.NextDataBounds

namespace Toromi.NextData
open Sparse CubicData
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

/-- For a shear of unit polarization along coordinate i and frequency k, the
product with cos(m·x) has real coefficients (m cᵢ + c mᵢ)/4 at ±(m±k). -/
def shearTest (k : Wave) (ci mi : ℚ) : Poly :=
  let raw := ThreeShear.realVec (3*ci/4) ((2*ci+mi)/4) ((2*ci-mi)/4)
  merge (Collision.pair (m.plus k) raw) (Collision.pair (m.plus k.neg) raw)

def w : Poly := project (merge (shearTest ⟨0,0,2⟩ 0 3)
  (merge (shearTest ⟨1,0,0⟩ 1 2) (shearTest ⟨0,1,0⟩ (-1) 2)))

def signedW (original : Bool) : Poly :=
  w.map fun r => if !original && CubicData.pair key r.k then ⟨r.k,r.v.scale (-1)⟩ else r

def pairing (a b : Poly) : ℚ :=
  (a.map fun r => (dot r.v.conj (coeff b r.k)).re).sum

def beta (original : Bool) : ℚ := if original then 1151/16128 else -2875/48384
def price (original : Bool) (j : ℕ) : ℚ :=
  match j with
  | 3 => 4 * beta original
  | 4 => if original then -283/672 else 1961/6048
  | 5 => if original then -1043803/5189184 else 2101259/3459456
  | 6 => if original then 1174406263/1805836032 else -1165917743/601945344
  | _ => 0

theorem test_legal (s : Bool) :
    (signedW s).length = 12 ∧ isReal (signedW s) = true ∧
    isSolenoidal (signedW s) = true ∧ meanZero (signedW s) = true := by
  cases s <;> decide +kernel

theorem test_moments (s : Bool) :
    rowSquare (laplacian 1 (signedW s)) = 3664 ∧
    ((signedW s).map (fun r => r.k.sq * r.v.absSq)).sum = 655/4 := by
  cases s <;> decide +kernel

theorem support_misses_jet (j : Fin 4) :
    ∀ r ∈ w, coeff (jet j.val) r.k = Vec.zero := by
  fin_cases j <;> simp only [jet, cache2_eq, cache3_eq] <;> decide +kernel

theorem signed_prices (s : Bool) (j : Fin 7) :
    -pairing (signedW s) (residual j.val) = price s j.val := by
  fin_cases j <;> cases s <;>
    simp only [residual_zero.1,residual_zero.2.1,residual_zero.2.2,rows3_eq,rows4_eq,rows5_eq,rows6_eq] <;>
    decide +kernel

end Toromi.NextData
