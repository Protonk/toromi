import Toromi.TorusSeries
import Toromi.OpeningWeightBase
import Toromi.MildState

namespace Toromi.TorusTime
open Sobolev PeriodicStability TorusSeries SuccessorProcedure Set
open scoped Topology
noncomputable section

private def row (j : Fin 3) (x : Point) (U : Hilbert) (k : Lattice) : ℂ :=
  character k x * (PeriodicL2.unweight U k) j

private theorem rows (j : Fin 3) (x : Point) (U : Hilbert) :
    Summable (fun k => ‖row j x U k‖) ∧ (∑' k, ‖row j x U k‖) ≤ 8*‖U‖ := by
  have v : Summable (fun k => ‖PeriodicL2.unweight U k‖) := by
    apply (OpeningWeight.cap_summable 0 U).congr
    intro k
    simp [OpeningWeight.weightedRow,OpeningWeight.cap]
  have per (k) : ‖row j x U k‖ ≤ ‖PeriodicL2.unweight U k‖ := by
    simpa only [row,norm_mul,unit,one_mul] using PiLp.norm_apply_le (PeriodicL2.unweight U k) j
  have h := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) per v
  have total : (∑' k, ‖PeriodicL2.unweight U k‖) ≤ 8*‖U‖ := by
    simpa only [OpeningWeight.amount,OpeningWeight.weightedRow,OpeningWeight.cap,Nat.min_zero,pow_zero,one_mul]
      using OpeningWeight.cap_size 0 U
  exact ⟨h,(h.tsum_le_tsum per v).trans total⟩

private def linear (j : Fin 3) (x : Point) : Hilbert →ₗ[ℝ] ℂ where
  toFun U := ∑' k, row j x U k
  map_add' U V := by
    have add (k) : row j x (U+V) k = row j x U k+row j x V k := by
      simp only [row,map_add]
      exact mul_add ..
    simp only [add,(rows j x U).1.of_norm.tsum_add (rows j x V).1.of_norm]
  map_smul' r U := by
    have smul (k) : row j x (r • U) k = r • row j x U k := by
      simp only [row,map_smul]
      change character k x*((r:ℂ)*(PeriodicL2.unweight U k) j) =
        (r:ℂ)*(character k x*(PeriodicL2.unweight U k) j)
      ring
    simp only [smul,tsum_const_smul'',RingHom.id_apply]

/-- Point evaluation after removing the H³ weight. Its boundedness permits
passing a right strong time derivative through the same full Fourier series. -/
def evaluation (j : Fin 3) (x : Point) : Hilbert →L[ℝ] ℂ :=
  (linear j x).mkContinuous 8 (fun U => (norm_tsum_le_tsum_norm (rows j x U).1).trans (rows j x U).2)

theorem evaluation_apply (j : Fin 3) (x : Point) (U : Hilbert) :
    evaluation j x U = velocity (fun k => PeriodicL2.unweight U k) j x := rfl

theorem evaluation_bound (j : Fin 3) (x : Point) : ‖evaluation j x‖ ≤ 8 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

theorem evaluates (j : Fin 3) (x : Point) (v : State) :
    evaluation j x (hilbert3 v) = velocity v.val j x := by
  rw [evaluation_apply]
  exact congrArg (fun u : Coeffs => velocity u j x)
    (funext (PeriodicL2.unweight_modes v.property.1.1 (fun _ => rfl)))

theorem physical_derivative (M : SameSolution.MaximalIVP) (v : State) {t : ℝ}
    (nonneg : 0 ≤ t) (life : before (M.limit v) t) (j : Fin 3) (x : Point) :
    HasDerivWithinAt (fun s => velocity (M.value v s).val j x)
      (velocity (vectorField 1 (M.value v t).val) j x) (Ici t) t := by
  let d := M.equation v t nonneg life
  have h := (evaluation j x).hasFDerivAt.comp_hasDerivWithinAt t d.right
  have b0 := (MildState.product_admissible d.legal d.legal (convolution_converges
    (lower_order d.legal.1 (by decide : 0 ≤ 5) d.spatial)
    (lower_order d.legal.1 (by decide : 1 ≤ 5) d.spatial))).1
  have mean : vectorField 1 (M.value v t).val 0 = 0 := by
    simp only [vectorField,PeriodicStability.laplacian,(M.value v t).property.1.1,
      smul_zero,b0,add_zero]
  have value : evaluation j x d.du = velocity (vectorField 1 (M.value v t).val) j x := by
    rw [evaluation_apply]
    exact congrArg (fun u : Coeffs => velocity u j x) (funext (PeriodicL2.unweight_modes mean d.equation))
  change HasDerivWithinAt (fun s => evaluation j x (hilbert3 (M.value v s))) (evaluation j x d.du) (Ici t) t at h
  simpa only [evaluates,value] using h

end
end Toromi.TorusTime
