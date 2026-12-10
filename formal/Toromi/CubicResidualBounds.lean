import Toromi.CubicData

namespace Toromi.CubicData
open Sparse
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

/-- Materialize intermediate rows during elaboration. The elaborator quotes ordinary coefficient data.
Each equality below checks those rows against the projected convolution in the kernel. -/
private meta def quoteRow (m : Mode) : Lean.Expr :=
  let c (z : Gaussian) := Lean.mkApp2 (Lean.mkConst ``Gaussian.mk) (Lean.toExpr z.re) (Lean.toExpr z.im)
  let k := Lean.mkApp3 (Lean.mkConst ``Wave.mk) (Lean.toExpr m.k.x) (Lean.toExpr m.k.y) (Lean.toExpr m.k.z)
  let v := Lean.mkApp3 (Lean.mkConst ``Vec.mk) (c m.v.x) (c m.v.y) (c m.v.z)
  Lean.mkApp2 (Lean.mkConst ``Mode.mk) k v

private meta def quotePoly (a : Poly) := Lean.Meta.mkListLit (Lean.mkConst ``Mode) (a.map quoteRow)

def cache2 : Poly := by run_tac do Lean.Elab.Tactic.closeMainGoal `cache2 (← quotePoly C2)
def cache3 : Poly := by run_tac do Lean.Elab.Tactic.closeMainGoal `cache3 (← quotePoly C3)
theorem cache2_eq : C2 = cache2 := by decide +kernel
theorem cache3_eq : C3 = cache3 := by
  simp only [C3,driver2,cache2_eq]
  decide +kernel

def rows3 : Poly := by run_tac do Lean.Elab.Tactic.closeMainGoal `rows3 (← quotePoly (residual 3))
theorem rows3_eq : residual 3 = rows3 := by
  simp only [residual,layer,ordered,jet,cache2_eq,cache3_eq]
  decide +kernel
private theorem checked3 : (residual 3).length = 146 ∧ ProducedMode.majorant 0 (residual 3) ≤ 781 := by
  rw [rows3_eq]
  decide +kernel
def rows4 : Poly := by run_tac do Lean.Elab.Tactic.closeMainGoal `rows4 (← quotePoly (residual 4))
theorem rows4_eq : residual 4 = rows4 := by
  simp only [residual,layer,ordered,jet,cache2_eq,cache3_eq]
  decide +kernel
private theorem checked4 : (residual 4).length = 250 ∧ ProducedMode.majorant 0 (residual 4) ≤ 631 := by
  rw [rows4_eq]
  decide +kernel
def rows5 : Poly := by run_tac do Lean.Elab.Tactic.closeMainGoal `rows5 (← quotePoly (residual 5))
theorem rows5_eq : residual 5 = rows5 := by
  simp only [residual,layer,ordered,jet,cache2_eq,cache3_eq]
  decide +kernel
private theorem checked5 : (residual 5).length = 388 ∧ ProducedMode.majorant 0 (residual 5) ≤ 1064 := by
  rw [rows5_eq]
  decide +kernel
def rows6 : Poly := by run_tac do Lean.Elab.Tactic.closeMainGoal `rows6 (← quotePoly (residual 6))
theorem rows6_eq : residual 6 = rows6 := by
  simp only [residual,layer,ordered,jet,cache3_eq]
  decide +kernel
private theorem checked6 : (residual 6).length = 556 ∧ ProducedMode.majorant 0 (residual 6) ≤ 1306 := by
  rw [rows6_eq]
  decide +kernel


theorem residual_counts : [3,4,5,6].map (fun n => (residual n).length) = [146,250,388,556] := by
  simp only [List.map_cons,List.map_nil,checked3.1,checked4.1,checked5.1,checked6.1]

theorem residual_bounds : ProducedMode.majorant 0 (residual 3) ≤ 781 ∧
    ProducedMode.majorant 0 (residual 4) ≤ 631 ∧ ProducedMode.majorant 0 (residual 5) ≤ 1064 ∧
    ProducedMode.majorant 0 (residual 6) ≤ 1306 :=
  ⟨checked3.2,checked4.2,checked5.2,checked6.2⟩

end Toromi.CubicData
