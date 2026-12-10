import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace Toromi.GlobalControl
open Finset Matrix
noncomputable section

abbrev Tensor := Matrix (Fin 3) (Fin 3) ℝ
def frobSq (D : Tensor) := ∑ i, ∑ j, (D i j)^2

/-- A symmetric trace-free matrix in its five independent real entries. -/
def strain (a b x y z : ℝ) : Tensor := !![a,x,y; x,b,z; y,z,-(a+b)]

private theorem strain_coordinates {D : Tensor} (s : D.IsSymm) (t : D.trace = 0) :
    D = strain (D 0 0) (D 1 1) (D 0 1) (D 0 2) (D 1 2) := by
  have t' : D 0 0 + D 1 1 + D 2 2 = 0 := by simpa [Matrix.trace,Fin.sum_univ_three] using t
  ext i j
  fin_cases i <;> fin_cases j <;> simp [strain]
  all_goals first | exact s.apply _ _ | linarith only [t']

/-- Sharp pointwise strain inequality in Frobenius units. Pair D with the
trace-free part of its square, without eigenvalue or smoothness assumptions. -/
theorem trace_cube_sq {D : Tensor} (s : D.IsSymm) (t : D.trace = 0) :
    6*(Matrix.trace (D*D*D))^2 ≤ (frobSq D)^3 := by
  let W : Tensor := fun i j => (D*D) i j - if i = j then frobSq D/3 else 0
  let I := (univ : Finset (Fin 3)) ×ˢ (univ : Finset (Fin 3))
  have cs := sum_mul_sq_le_sq_mul_sq I (fun p => D p.1 p.2) (fun p => W p.1 p.2)
  have calcForm (a b x y z : ℝ) (h : D = strain a b x y z) :
      (∑ p ∈ I, D p.1 p.2 * W p.1 p.2) = (D*D*D).trace ∧
      6*(∑ p ∈ I, (W p.1 p.2)^2) = (frobSq D)^2 := by
    subst D
    simp only [I,sum_product]
    simp [W,frobSq,strain,Matrix.mul_apply,Matrix.trace,Fin.sum_univ_three]
    constructor <;> ring
  obtain ⟨pair,norm⟩ := calcForm _ _ _ _ _ (strain_coordinates s t)
  rw [pair] at cs
  have dn : (∑ p ∈ I, (D p.1 p.2)^2) = frobSq D := by simp only [I,frobSq,sum_product]
  rw [dn] at cs
  nlinarith only [cs,congrArg (frobSq D * ·) norm]

/-- Local algebra behind periodic Betchov integration, with the vorticity
components explicit. The skew part is half the cross-product matrix. -/
theorem betchov_polynomial (a b x y z p q r : ℝ) :
    let D := strain a b x y z
    let O : Tensor := !![0,-r/2,q/2; r/2,0,-p/2; -q/2,p/2,0]
    let M := D+O
    let ω : Fin 3 → ℝ := ![p,q,r]
    (M*M*M).trace = (D*D*D).trace + (3/4)*∑ i, ∑ j, ω i*D i j*ω j ∧
      (M*M*M).trace = 3*M.det := by
  simp [strain,Matrix.trace,Fin.sum_univ_three,Matrix.det_fin_three]
  constructor <;> ring

end
end Toromi.GlobalControl
