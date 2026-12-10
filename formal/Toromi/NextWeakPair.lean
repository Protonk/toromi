import Toromi.NextReceiverBase
import Toromi.NextDataTest

namespace Toromi.NextReceiver
open Sobolev PeriodicStability EndpointConversion
open scoped InnerProductSpace
noncomputable section

/-- Real Fourier Parseval pairing, summing each signed coefficient of the test. -/
def weakPair (p : Poly) (u : Coeffs) :=
  (p.map fun r => (inner ℂ (packed r.v) (u (seat r.k))).re).sum

theorem weakPair_coefficients (p q : Poly) :
    weakPair p (coefficients q) = (NextData.pairing p q : ℝ) := by
  induction p with
  | nil => simp [weakPair,NextData.pairing]
  | cons r p ih =>
    simp only [weakPair,NextData.pairing,List.map_cons,List.sum_cons,Rat.cast_add] at ih ⊢
    rw [ih]
    congr 1
    change (inner ℂ (packed r.v) (packed (coeff q r.k))).re = _
    simp [packed,PiLp.inner_apply,Fin.sum_univ_three,RCLike.inner_apply,Interpretation.component,
      Interpretation.embed,dot,Vec.conj,Gaussian.conj,Gaussian.plus,Gaussian.times,Complex.mul_re]
    ring

end
end Toromi.NextReceiver
