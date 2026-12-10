import Toromi.LifetimeScalingFlow
import Toromi.LifetimeMeasurement
import Toromi.LifetimeCertificateCut

namespace MeasuredShear
open Toromi Toromi.Lifetime Toromi.Lifetime.Certificate Toromi.Sobolev
open Toromi.SuccessorProcedure Toromi.GlobalControl Toromi.PeriodicStability
noncomputable section

/-- A velocity whose measured rows and two H⁵ tail budgets place it within a
strict distance of the covered heat shear has a global maximal solution. -/
theorem global_from_readings (u : State) {n K : ℕ} (hn : 0 < n) (hK : 0 < K)
    (close : let v := Scaling.state hn (heatShear 0)
      (∑ k ∈ cube K, negativeRow (u.val-v.val) k) +
        Real.sqrt (tailSquare K)*(sizeAt 5 u.val+sizeAt 5 v.val) < Real.exp (-(1:ℝ)/2)/3) :
    PeriodicIVP.flow.limit u = none := by
  let v := Scaling.state hn (heatShear 0)
  have mass := (measured_distance u v hK).trans_lt close
  have lip := (abs_le.mp (observable_lipschitz u v)).1
  have exact_value : observable v = Real.exp (-(1:ℝ)/2) := (Scaling.observable_state hn _).trans heat_actual
  rw [exact_value] at lip
  apply global_of_pos u
  linarith

/-- A twofold covering changes the clock at which a unit shear reaches half
its amplitude. A free switch there to zero still gives a false equality. -/
theorem free_join_rejected :
    observable (Scaling.state (N := 2) (by decide) (heatShear 0)) ≠
      pathWeight (fun t => 2*Real.exp (-(4*t))) (Real.log 2/4) *
        observable (shearState 0) := by
  have action := Scaling.action_rows (N := 2) (by decide) (fun t => (heatShear t).val) (Real.log 2/4)
  have mass (s : ℝ) : wiener (heatShear s).val = Real.exp (-s) := by
    simp only [heatShear,shear_mass,abs_of_pos (Real.exp_pos _)]
  simp only [Scaling.wiener_rows (by decide : 0 < 2),mass] at action
  norm_num at action
  have weight : pathWeight (fun t => 2*Real.exp (-(4*t))) (Real.log 2/4) =
      pathWeight (fun t => Real.exp (-t)) (Real.log 2) := by
    unfold pathWeight
    congr 2
    convert action using 1; ring_nf
  rw [Scaling.observable_state,weight,shear_zero,mul_one]
  exact cut_rejoin.1.ne

end
end MeasuredShear
