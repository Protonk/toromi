import Toromi.LifetimeLatticeBound
import Toromi.LifetimeThreshold

namespace Toromi.Lifetime
open Sobolev PeriodicStability GlobalControl SuccessorProcedure Finset Real

/-- Cauchy–Schwarz uses Euclidean frequency lengths on the full signed lattice. -/
theorem negative_h1_lattice (v : State) :
    minusOne v.val ≤ Real.sqrt (2519/150) * sizeAt 1 v.val := by
  let w := fun k : Lattice => 1 / (length k)^2
  let p := profile 1 v.val
  apply Real.tsum_le_of_sum_le (fun k => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
  intro S
  have row (k : Lattice) : negativeRow v.val k = w k * p k := by
    simp only [negativeRow, w, p, profile, pow_one]
    by_cases h : length k = 0
    · simp [h]
    · field_simp
  have square (k : Lattice) : (w k)^2 = 1 / (length k)^4 := by
    simp [w, ← pow_mul]
  have sw : ∑ k ∈ S, (w k)^2 ≤ (2519/150:ℝ) := by
    simpa only [square] using LatticeBound.finite_sum S
  have reg := lower_order v.property.1.1 (by decide : 1 ≤ 5) v.property.2
  apply (sum_congr rfl (fun k _ => row k)).le.trans
  exact (sum_mul_le_sqrt_mul_sqrt S w p).trans
    (mul_le_mul (Real.sqrt_le_sqrt sw)
      (Real.sqrt_le_sqrt (reg.sum_le_tsum S (fun _ _ => sq_nonneg _)))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- A finite maximal endpoint is bounded in the normalized L² energy of its initial datum. -/
theorem finite_endpoint_lattice (v : State) {m : ℝ} (hm : PeriodicIVP.flow.limit v = some m) :
    m ≤ (2519/1200) * (FixedReceiver.l2 v.val)^2 := by
  have bound := finite_endpoint_of_negative_h1 (by norm_num : (0:ℝ) < 2519/150) negative_h1_lattice v hm
  convert bound using 1
  ring

end Toromi.Lifetime
