import Toromi.NextWitnessData
import Toromi.CubicResidualBounds

namespace Toromi.NextWitness.Affine
open Sparse
def J := merge CubicData.C1 (merge (scale (2*ProducedMode.tau) CubicData.C2)
  (scale (3*ProducedMode.tau^2) CubicData.C3))

def R0 (v : Poly) := merge J (scale (-1) (ThreeShear.first 1 v))
def R1 (v : Poly) := scale (-1) (merge (laplacian 1 J) (merge (B v J) (B J v)))
def R2 := scale (-1) (B J J)

set_option maxRecDepth 262144
set_option maxHeartbeats 64000000

private meta def quoteRow (m : Mode) : Lean.Expr :=
  let c (z : Gaussian) := Lean.mkApp2 (Lean.mkConst ``Gaussian.mk) (Lean.toExpr z.re) (Lean.toExpr z.im)
  let k := Lean.mkApp3 (Lean.mkConst ``Wave.mk) (Lean.toExpr m.k.x) (Lean.toExpr m.k.y) (Lean.toExpr m.k.z)
  let v := Lean.mkApp3 (Lean.mkConst ``Vec.mk) (c m.v.x) (c m.v.y) (c m.v.z)
  Lean.mkApp2 (Lean.mkConst ``Mode.mk) k v
private meta def quotePoly (a : Poly) := Lean.Meta.mkListLit (Lean.mkConst ``Mode) (a.map quoteRow)

private def jtab : Poly := by run_tac do Lean.Elab.Tactic.closeMainGoal `jtab (← quotePoly J)
private def posTab : Poly := by run_tac do Lean.Elab.Tactic.closeMainGoal `posTab (← quotePoly (snapshot true))
private def negTab : Poly := by run_tac do Lean.Elab.Tactic.closeMainGoal `negTab (← quotePoly (snapshot false))
private theorem j_eq : J = jtab := by
  simp only [J,CubicData.cache2_eq,CubicData.cache3_eq]
  decide +kernel
private theorem snap_eq (b : Bool) : snapshot b = if b then posTab else negTab := by
  cases b <;> simp only [snapshot,CubicData.reference,CubicData.cache2_eq,CubicData.cache3_eq] <;> decide +kernel

theorem legalJ : isReal J = true ∧ isSolenoidal J = true ∧ meanZero J = true := by
  rw [j_eq]; decide +kernel

theorem bounds (b : Bool) : ProducedMode.majorant 0 (snapshot b) ≤ 4 ∧
    ProducedMode.majorant 1 (snapshot b) ≤ 5 ∧ ProducedMode.majorant 0 J ≤ 11 ∧
    ProducedMode.majorant 1 J ≤ 22 := by
  rw [snap_eq,j_eq]; cases b <;> decide +kernel

def base := CubicData.reference ProducedMode.tau
def extra (b : Bool) :=
  let o := offset b
  merge (laplacian 1 o) (merge (B base o) (merge (B o base) (B o o)))

theorem extra_bound (b : Bool) : ProducedMode.majorant 0 (extra b) ≤ 1/10^10 := by
  cases b <;> simp only [extra,base,CubicData.reference,CubicData.cache2_eq,CubicData.cache3_eq] <;> decide +kernel

theorem size_bounds (b : Bool) :
    Collision.hsq 3 (snapshot b) ≤ 6^2 ∧ Collision.hsq 3 J ≤ 26^2 ∧ Collision.hsq 2 J ≤ 13^2 := by
  rw [snap_eq,j_eq]; cases b <;> decide +kernel

theorem slope_rate (b : Bool) : |readB (snapshot b) J + readB J (snapshot b)| ≤ 1/10^7 ∧
    |readB J J| ≤ 1000 := by
  rw [j_eq,snap_eq]; cases b <;> decide +kernel

end Toromi.NextWitness.Affine
