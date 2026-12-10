import Toromi.CubicEstimates
import Toromi.CubicResidualBounds

namespace Toromi.CubicReference
open Sobolev PeriodicStability EndpointConversion CubicData OpeningPolynomial
open Set
noncomputable section

theorem residue_bound {t : ℝ} (ht : t ∈ Icc 0 endTime) :
    ‖PeriodicL2.unweight (residual 3 t)‖ ≤ 782*t^3 := by
  have t0 := ht.1
  let v (i : ℕ) := PeriodicL2.unweight (row 3 (CubicData.residual i))
  have b (i : ℕ) := unweight_row (CubicData.residual i)
  obtain ⟨b3,b4,b5,b6⟩ := CubicData.residual_bounds
  have e3 : ‖v 3‖ ≤ 781 := (b 3).trans (by exact_mod_cast b3)
  have e4 : ‖v 4‖ ≤ 631 := (b 4).trans (by exact_mod_cast b4)
  have e5 : ‖v 5‖ ≤ 1064 := (b 5).trans (by exact_mod_cast b5)
  have e6 : ‖v 6‖ ≤ 1306 := (b 6).trans (by exact_mod_cast b6)
  simp only [residual,map_add,map_smul]
  change ‖t^3 • v 3 + t^4 • v 4 + t^5 • v 5 + t^6 • v 6‖ ≤ _
  apply (norm_add_le ..).trans
  apply (add_le_add (norm_add_le ..) le_rfl).trans
  apply (add_le_add (add_le_add (norm_add_le ..) le_rfl) le_rfl).trans
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg ht.1 _)]
  have small : 781+631*t+1064*t^2+1306*t^3 ≤ (782:ℝ) := by
    have up : 781+631*t+1064*t^2+1306*t^3 ≤ 781+631*endTime+1064*endTime^2+1306*endTime^3 := by gcongr <;> exact ht.2
    exact up.trans (by norm_num [endTime,SuccessorBudget.tau,SuccessorBudget.duration])
  calc _ ≤ t^3*781+t^4*631+t^5*1064+t^6*1306 := by gcongr
       _ = (781+631*t+1064*t^2+1306*t^3)*t^3 := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right small (pow_nonneg ht.1 _)

end
end Toromi.CubicReference
