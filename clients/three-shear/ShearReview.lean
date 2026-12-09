import Toromi.Client.ShearData

namespace Toromi.ShearReview
open ThreeShear Sparse ShearData
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem control_jets : control_input = input 1 ∧ first 1 control_input = control_j1 ∧
    second 1 control_input control_j1 = control_j2 := by decide +kernel

theorem doubled_jets : doubled_input = input 2 ∧ first 1 doubled_input = doubled_j1 ∧
    second 1 doubled_input doubled_j1 = doubled_j2 := by decide +kernel

def reads (m : ℤ) (a d e : Poly) (left right total deriv taylor amplitude : Vec) : Bool :=
  let k := target m
  decide (coeff a k = .zero ∧ coeff d k = .zero ∧
    coeff (raw d a) k = left ∧ coeff (raw a d) k = right ∧ left.plus right = total ∧
    leray k total = deriv ∧ coeff e k = deriv ∧ coeff (scale (1/2) e) k = taylor ∧
    cosine taylor = amplitude)

theorem control_receiver : reads 1 control_input control_j1 control_j2 control_raw_left
    control_raw_right control_raw control_derivative control_quadratic control_cosine_quadratic = true ∧
    control_raw = realVec (-1/4) (-1/4) (-1/4) ∧ control_derivative = .zero := by decide +kernel

theorem doubled_receiver : reads 2 doubled_input doubled_j1 doubled_j2 doubled_raw_left
    doubled_raw_right doubled_raw doubled_derivative doubled_quadratic doubled_cosine_quadratic = true ∧
    doubled_raw = realVec (-1/2) (-1/2) (-1/4) ∧ doubled_derivative = realVec (-1/4) (-1/4) (1/4) ∧
    doubled_quadratic = realVec (-1/8) (-1/8) (1/8) ∧
    doubled_cosine_quadratic = realVec (-1/4) (-1/4) (1/4) := by decide +kernel

def halfJet := scale (1/2) doubled_j2
theorem polynomial_receiver (t : ℚ) :
    (coeff (polynomial doubled_input doubled_j1 halfJet t) (target 2)).z.re = t^2/8 := by
  rw [polynomial_read]
  have h : (coeff doubled_input (target 2)).z.re = 0 ∧ (coeff doubled_j1 (target 2)).z.re = 0 ∧
      (coeff halfJet (target 2)).z.re = 1/8 := by decide +kernel
  rw [h.1, h.2.1, h.2.2]; ring

theorem trial_admissible : [doubled_input,doubled_j1,halfJet].all
    (fun a => isReal a && isSolenoidal a && meanZero a) = true := by decide +kernel

def defect := residual doubled_input doubled_j1 halfJet

theorem residual_zero : defect 0 = rho0 ∧ rho0 = [] ∧ defect 1 = rho1 ∧ rho1 = [] := by decide +kernel
theorem residual_two : defect 2 = rho2 := by decide +kernel
theorem residual_three : defect 3 = rho3 := by decide +kernel
theorem residual_four : defect 4 = rho4 := by decide +kernel

theorem norm_sums : [doubled_input,doubled_j1,halfJet].map gradSum = gradient_sums ∧
    [rho0,rho1,rho2,rho3,rho4].map residualSum = residual_sums ∧
    gradient_sums.sum ≤ g ∧ residual_sums.sum ≤ r ∧ weightedSum doubled_input = initial_weighted_sum ∧
    initial_weighted_sum = 8 := by decide +kernel

/-- The fixed-point ball has radius 16. 1/128 is the positive square root of Tloc. -/
theorem lifespan_budget : 0 < Tloc ∧ (1/128 : ℚ)^2 = Tloc ∧
    initial_weighted_sum + 2*(1/128 : ℚ)*16^2 ≤ 16 ∧ 2*(1/128 : ℚ)*(16+16) ≤ 1/2 := by decide +kernel

theorem interval_budget : 0 < g ∧ 0 < r ∧ 0 < tau ∧ tau ≤ 1 ∧ 2*tau ≤ Tloc ∧
    2*g*tau ≤ 1 ∧ 32*r*tau ≤ 3 := by decide +kernel

theorem receiver_margin : cubic_error_factor = 2*r/3 ∧ receiver_lower_factor = 1/16 ∧
    0 < receiver_lower_factor ∧
    cubic_error_factor*tau ≤ doubled_quadratic.z.re - receiver_lower_factor := by decide +kernel

theorem interval_values : g = 107 ∧ r = 632 ∧ Tloc = 1/16384 ∧ tau = 1/32768 := by decide +kernel

end Toromi.ShearReview
