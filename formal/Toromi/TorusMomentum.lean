import Toromi.TorusCalculus
import Toromi.TorusPressure
import Toromi.TorusTime

namespace Toromi.TorusMomentum
open Sobolev PeriodicStability TorusSeries TorusCalculus SuccessorProcedure
open Set
noncomputable section

/-- Physical momentum on the periodic cover: the full signed Fourier RHS
is the ordinary spatial Laplacian, transport, and the pressure gradient. -/
theorem spatial_rhs {a : Coeffs} (legal : admissible a) (reg : regular 5 a) (j : Fin 3) (x : Point) :
    velocity (vectorField 1 a) j x = (∑ i, dx i (dx i (velocity a j)) x) -
      (∑ i, velocity a i x * dx i (velocity a j) x) - dx j (series (TorusPressure.pressure a)) x := by
  have l2 := (OpeningWeight.sobolev_fourier 2 a legal.1 (lower_order legal.1 (by decide) reg)).1
  have heat : Summable (fun k => ‖PeriodicStability.laplacian a k j‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ l2
    intro k
    change ‖(-(length k)^2 : ℝ) • a k j‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (a k) j) (sq_nonneg _)
  have raw : Summable (fun k => ‖TorusPressure.raw a k j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => PiLp.norm_apply_le (TorusPressure.raw a k) j)
      (TorusPressure.summable_raw legal reg)
  have grad := TorusPressure.summable_gradient legal reg j
  have adv : Summable (fun k => ‖bilinear a a k j‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (raw.add grad)
    intro k
    rw [TorusPressure.split]
    exact norm_sub_le ..
  have mode (k : Lattice) : vectorField 1 a k j = PeriodicStability.laplacian a k j + bilinear a a k j := by
    simp [vectorField]
  change series (fun k => vectorField 1 a k j) x = _
  simp_rw [mode]
  rw [series_add heat adv,TorusCalculus.laplacian a j legal reg x,TorusPressure.physical_gradient legal reg]
  simp_rw [TorusPressure.split a _ j]
  rw [series_sub raw grad]
  have conv := transport a a j legal legal reg reg x
  change series (fun k => TorusPressure.raw a k j) x = _ at conv
  rw [conv]
  unfold velocity
  ring

/-- Right time derivative of the actual synthesized velocity on its domain,
with all three physical spatial terms evaluated at the same state and point. -/
theorem momentum (M : SameSolution.MaximalIVP) (v : State) {t : ℝ}
    (ht : 0 ≤ t) (alive : before (M.limit v) t) (j : Fin 3) (x : Point) :
    let a := (M.value v t).val
    HasDerivWithinAt (fun s => velocity (M.value v s).val j x)
      ((∑ i, dx i (dx i (velocity a j)) x) - (∑ i, velocity a i x * dx i (velocity a j) x) -
        dx j (series (TorusPressure.pressure a)) x) (Ici t) t := by
  have d := TorusTime.physical_derivative M v ht alive j x
  rwa [spatial_rhs (M.value v t).property.1 (M.value v t).property.2] at d

end
end Toromi.TorusMomentum
