import Toromi.CubicFlow

namespace Toromi.NextReceiver
open Sobolev PeriodicStability FixedReceiver SignedObservable CubicReference
open scoped InnerProductSpace
noncomputable section

def m : Lattice := (3,2,2)
def test : CVec := -FixedReceiver.test
def Y := quadrature test
def rate (u : Coeffs) := Y (bilinear u u m)
def linear (u : Coeffs) := Y (bilinear (ref 0) u m) + Y (bilinear u (ref 0) m)

theorem Y_eq (z : CVec) : Y z = (z 2 - z 1).im := by
  change (inner ℂ (-FixedReceiver.test) z).re = _
  rw [inner_neg_left,Complex.neg_re,FixedReceiver.read_inner]
  simp [FixedReceiver.read]

theorem perpendicular : inner ℂ test (freq m) = 0 := by
  norm_num [m,test,FixedReceiver.test,freq,PiLp.inner_apply,Fin.sum_univ_three,
    RCLike.inner_apply,Matrix.cons_val_two]

theorem frequency : length m ^ 2 = 17 := by
  rw [EndpointConversion.frequency_sq]
  norm_num [m,EndpointConversion.wave,Wave.sq]

theorem price : length m * ‖test‖ ≤ 6 := by
  have h : ‖test‖^2 = 2 := by
    norm_num [test,FixedReceiver.test,EuclideanSpace.norm_eq,Fin.sum_univ_three,Matrix.cons_val_two]
  nlinarith only [show (length m * ‖test‖)^2 = 34 by rw [mul_pow,frequency,h]; norm_num,
    sq_nonneg (length m * ‖test‖ - 6)]

end
end Toromi.NextReceiver
