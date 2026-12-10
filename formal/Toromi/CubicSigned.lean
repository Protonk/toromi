import Toromi.CubicEstimates
import Toromi.ThirdInput

namespace Toromi.CubicReference
open Sobolev PeriodicStability EndpointConversion SignedObservable ThirdInput Set
noncomputable section

theorem direction_read (z : CVec) : quadrature direction z = (z 1-z 2).re := by
  change (inner ℂ direction z).re = _
  simp [direction,PiLp.inner_apply,Fin.sum_univ_three,RCLike.inner_apply,sub_eq_add_neg]

theorem row_read (p : Poly) : quadrature direction (coefficients p n) =
    (CubicData.read (coeff p CubicData.key) : ℝ) := by
  rw [direction_read]
  simp [coefficients,n,CubicData.key,CubicData.read,wave,Interpretation.component,Interpretation.embed]

/-- The signed nonlinear forcing of the cosine reading includes all ordered rows through degree six. -/
theorem reference_rate (t : ℝ) : rateAt (ref t) =
    43/216*t^3 - 17/108*t^4 - 2995/3456*t^5 + 7/4*t^6 := by
  have price (i : ℕ) (hi : i < 7) : quadrature direction (level i n) = (CubicData.expectedDegree i : ℝ) :=
    (row_read _).trans (congrArg ((↑) : ℚ → ℝ) (CubicData.rate_layers ⟨i,hi⟩))
  rw [rateAt,expanded]
  simp only [map_add,map_smul,smul_eq_mul]
  simp (disch := decide) only [price]
  norm_num [CubicData.expectedDegree]
  ring

theorem reference_rate_lower {t : ℝ} (ht : t ∈ Icc 0 endTime) :
    3/16*t^3 ≤ rateAt (ref t) := by
  rw [reference_rate]
  have small := ht.2.trans end_small
  have sq : t^2 ≤ t := by nlinarith only [mul_nonneg ht.1 (show 0 ≤ 1-t by linarith only [small])]
  have c : (3:ℝ)/16 ≤ 43/216-17/108*t-2995/3456*t^2+7/4*t^3 := by
    linarith only [small,sq,pow_nonneg ht.1 3]
  nlinarith only [mul_le_mul_of_nonneg_right c (pow_nonneg ht.1 3)]

/-- The retained centre has no component at the new key in any of its four rows. -/
theorem blind (t : ℝ) : ref t n = 0 := by
  obtain ⟨a,b,c,d⟩ := CubicData.empty_receiver
  change coefficients CubicData.C0 n + t • coefficients CubicData.C1 n +
    t^2 • coefficients CubicData.C2 n + t^3 • coefficients CubicData.C3 n = 0
  rw [coefficients_zero _ _ a,coefficients_zero _ _ b,coefficients_zero _ _ c,coefficients_zero _ _ d]
  simp

theorem receiver_frequency : length n ^ 2 = 12 := by
  rw [EndpointConversion.frequency_sq]
  norm_num [n,wave,Wave.sq]

end
end Toromi.CubicReference
