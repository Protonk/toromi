import Toromi.LifetimeCertificateCut
import Toromi.LifetimeMinimum

namespace Toromi.Lifetime.Certificate
open Sobolev PeriodicStability EndpointConversion Real
noncomputable section

/-- The two signed unit-frequency coefficients both have length |A|/2. -/
theorem shear_size (A : ℝ) : sizeAt 5 (shearState A).val = |A| / sqrt 2 := by
  have unit := finite_norm_sq 5 shearTable
  have rows : Collision.hsq 5 shearTable = 1/2 := by decide +kernel
  rw [rows, totalSize, sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)] at unit
  norm_num at unit
  have row (k : Lattice) : profile 5 (shearState A).val k ^ 2 =
      A^2 * profile 5 (coefficients shearTable) k ^ 2 := by
    change (length k ^ 5 * ‖A • coefficients shearTable k‖)^2 = _
    rw [norm_smul, Real.norm_eq_abs, profile]
    ring_nf
    rw [sq_abs]
    ring
  unfold sizeAt totalSize
  simp_rw [row]
  rw [tsum_mul_left, unit, mul_one_div, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]

end
end Toromi.Lifetime.Certificate

namespace Toromi.Lifetime
open Sobolev PeriodicStability SuccessorProcedure Filter Real Certificate
open scoped Topology
noncomputable section

/-- A global heat shear on the boundary gives an upper bound at every fixed radius. -/
theorem ballMinimum_shear_bound {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ ballMinimum R ∧ ballMinimum R ≤ exp (-R^2) := by
  obtain ⟨⟨a, _, ha⟩, least⟩ := ballMinimum_spec hR
  have size : sizeAt 5 (shearState (sqrt 2 * R)).val = R := by
    rw [shear_size, abs_mul, abs_of_nonneg (sqrt_nonneg _), abs_of_nonneg hR]
    field_simp
  have val := least _ size.le
  rw [shear_observable, mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at val
  exact ⟨ha ▸ G_nonneg (flowPrefix a), val.trans_eq (by congr 1; ring)⟩

theorem ballMinimum_tendsto_zero : Tendsto ballMinimum atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0)))
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR using (ballMinimum_shear_bound hR).1
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR using (ballMinimum_shear_bound hR).2

end
end Toromi.Lifetime
