import Toromi.CubicFlow
import Toromi.NextDataJet

namespace Toromi.NextEstimates
open Sobolev PeriodicStability EndpointConversion CubicData CubicReference
open OpeningPolynomial (row)
open FixedReceiver SuccessorProcedure Set
noncomputable section

theorem row_bound (a : Poly) (q : ℚ) (hq : 0 ≤ q)
    (h : Collision.hsq 0 a ≤ q^2) : ‖row 0 a‖ ≤ (q : ℝ) := by
  have square := finite_norm_sq 0 a
  have rwNorm : ‖row 0 a‖ = totalSize (profile 0 (coefficients a)) := weighted_norm _ (fun _ => rfl)
  rw [←rwNorm] at square
  apply le_of_sq_le_sq _ (by exact_mod_cast hq)
  rw [square]
  exact_mod_cast h

/-- Distance of the cubic velocity to the initial shear, in normalized L². -/
theorem displacement {t : ℝ} (time : t ∈ Icc 0 endTime) :
    l2 (ref t - coefficients C0) ≤ 13/4*t := by
  let change := reference 0 t - row 0 C0
  have mode (k : Lattice) : change k = PeriodicStability.weighted 0 (ref t - coefficients C0) k := by
    change reference 0 t k - PeriodicStability.weighted 0 (coefficients C0) k = _
    rw [reference_mode]
    simp [PeriodicStability.weighted]
  have size : l2 (ref t - coefficients C0) = ‖change‖ := by
    have p0 : profile 0 (ref t-coefficients C0) = fun k => ‖(ref t-coefficients C0) k‖ := by
      funext k; simp [profile]
    simpa only [sizeAt,p0,l2] using (weighted_norm change mode).symm
  obtain ⟨_,h1,h2,h3⟩ := NextData.jet_hsq
  have b1 := row_bound C1 _ (by norm_num) h1
  have b2 := row_bound C2 _ (by norm_num) h2
  have b3 := row_bound C3 _ (by norm_num) h3
  push_cast at b1 b2 b3
  have t0 := time.1
  have small := time.2.trans end_small
  have px : (649:ℝ)/200+8*t+15*t^2 ≤ 13/4 := by
    have sq := pow_le_pow_left₀ t0 small 2
    linarith only [small,sq]
  rw [size]
  have eq : change = t • row 0 C1 + t^2 • row 0 C2 + t^3 • row 0 C3 := by
    dsimp only [change,CubicReference.reference,polynomial]; abel
  rw [eq]
  apply (norm_add_le ..).trans
  apply (add_le_add (norm_add_le ..) le_rfl).trans
  simp only [norm_smul, Real.norm_eq_abs,abs_of_nonneg t0,abs_of_nonneg (sq_nonneg t),
    abs_of_nonneg (pow_nonneg t0 3)]
  calc _ ≤ t*(649/200)+t^2*8+t^3*15 := by gcongr
       _ = (649/200+8*t+15*t^2)*t := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right px t0

end
end Toromi.NextEstimates
