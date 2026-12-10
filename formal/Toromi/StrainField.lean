import Toromi.ObservablePairing
import Toromi.GlobalControlStrain

namespace Toromi.StrainField
open Sobolev PeriodicStability TorusSeries Finset Matrix
open scoped InnerProductSpace
noncomputable section

abbrev Tensor := Matrix (Fin 3) (Fin 3) ℂ
abbrev Entries := EuclideanSpace ℂ (Fin 3 × Fin 3)
def grad (k : Lattice) (z : CVec) (i j : Fin 3) := symbol j k * z i
def gradient (u : Coeffs) (x : Point) : Tensor := fun i j => series (fun k => grad k (u k) i j) x
def sym (A : Tensor) : Tensor := fun i j => (A i j + A j i)/2
def row (k : Lattice) (z : CVec) : Entries :=
  WithLp.toLp 2 (fun ij => (grad k z ij.1 ij.2 + grad k z ij.2 ij.1)/2)
def cubicGradient (A : Tensor) : ℂ := ∑ i, ∑ j, ∑ l, A i j*A l j*A i l

/-- Integration by parts of the transport term gives this cubic contraction.
Its correction to the symmetric-strain polynomial is exactly the determinant. -/
theorem cubic_decomposition {A : Tensor} (tr : A.trace=0) :
    cubicGradient A = (4/3)*((sym A)*(sym A)*(sym A)).trace - A.det := by
  have traceZero : A 2 2 = -(A 0 0 + A 1 1) := by
    have h : A 0 0 + A 1 1 + A 2 2 = 0 := by simpa only [Matrix.trace,Fin.sum_univ_three,Matrix.diag] using tr
    linear_combination h
  simp only [cubicGradient,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_three,sym,Matrix.det_fin_three,traceZero]
  ring

theorem row_apply (k : Lattice) (z : CVec) (i j : Fin 3) :
    row k z (i,j) = (grad k z i j+grad k z j i)/2 := rfl

end
end Toromi.StrainField
