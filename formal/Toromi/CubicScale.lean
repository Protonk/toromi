import Toromi.CubicClock
import Toromi.CubicSigned

namespace Toromi.CubicHandoff
open SuccessorProcedure CubicClock FixedReceiver CubicReference
noncomputable section

/-- Real, transverse, mean-zero H⁵ states in a tube about a specified, fully
reconstructible reference. The absolute velocity band is received separately. -/
structure Enclosure (time mass : ℝ) (v : State) : Prop where
  summable : Summable (EndpointConversion.weighted v.val)
  analytic : (∑' k, EndpointConversion.weighted v.val k) ≤ mass
  close : l2 (v.val-ref time) ≤ 391*time^4
  signed : time^4/256 ≤ measured v ∧ measured v ≤ 3*time^4/32

end
end Toromi.CubicHandoff

namespace Toromi.CubicScale
open Sobolev PeriodicStability EndpointConversion ThirdInput SuccessorProcedure
open FixedReceiver CubicHandoff CubicReference Set
noncomputable section

def partner : Lattice := (1,0,0)

theorem background (t : ℝ) : ((ref t) partner 1).re = 1/2-t/2+t^2/8+17*t^3/24 := by
  have row (p : Poly) : (coefficients p partner 1).re = ((coeff p CubicData.axis).y.re : ℝ) := by
    simp [coefficients,partner,wave,CubicData.axis,Interpretation.embed,Interpretation.component]
  change (coefficients CubicData.C0 partner 1 + (t:ℂ)*coefficients CubicData.C1 partner 1 +
    ((t^2:ℝ):ℂ)*coefficients CubicData.C2 partner 1 +
    ((t^3:ℝ):ℂ)*coefficients CubicData.C3 partner 1).re = _
  simp only [Complex.add_re,Complex.re_ofReal_mul,row,CubicData.axis_rows.1,
    CubicData.axis_rows.2.1,CubicData.axis_rows.2.2.1,CubicData.axis_rows.2.2.2]
  push_cast
  ring

private theorem squared_diff {v w : Coeffs} (hv : regular 0 v) (hw : regular 0 w) :
    squareSummable (v-w) := by
  simpa only [squareSummable,regular,profile,pow_zero,one_mul] using SuccessorStrong.regular_sub hv hw

private theorem reg0 (v : State) : regular 0 v.val :=
  lower_order v.property.1.1 (by decide : 0 ≤ 5) v.property.2

theorem coefficient_error {t m : ℝ} {v : State} (packet : Enclosure t m v) (k : Lattice) :
    ‖v.val k-ref t k‖ ≤ 391*t^4 :=
  (coefficient_le _ (squared_diff (reg0 v) (reference_regular 0 t)) k).trans packet.close

theorem new_amplitude {t m : ℝ} {v : State} (packet : Enclosure t m v) : ‖v.val n‖ ≤ 391*t^4 := by
  simpa only [blind,sub_zero] using coefficient_error packet n

theorem retained_partner {t m : ℝ} {v : State} (time : t ∈ Icc 0 endTime) (packet : Enclosure t m v) :
    2/5 < (v.val partner 1).re := by
  let z := v.val partner-ref t partner
  have b := (Complex.abs_re_le_norm (z 1)).trans ((PiLp.norm_apply_le z 1).trans (coefficient_error packet partner))
  change |(v.val partner 1).re-(ref t partner 1).re| ≤ _ at b
  rw [background] at b
  have small := time.2.trans end_small
  have high := pow_le_pow_left₀ time.1 small 4
  norm_num at high
  linarith only [(abs_le.mp b).1,small,high,sq_nonneg t,pow_nonneg time.1 3]

/-- Losing the working partner has a measured cost. Any torus profile
supported on the doubled lattice is an instance, at any translation/amplitude. -/
theorem scale_separation {t m : ℝ} {v : State} (time : t ∈ Icc 0 endTime)
    (packet : Enclosure t m v) (w : State) (missing : w.val partner = 0) :
    2/5 < l2 (v.val-w.val) := by
  have component := (le_abs_self (v.val partner 1).re).trans ((Complex.abs_re_le_norm _).trans
    (PiLp.norm_apply_le (v.val partner) 1))
  have b := coefficient_le _ (squared_diff (reg0 v) (reg0 w)) partner
  change ‖v.val partner-w.val partner‖ ≤ _ at b
  rw [missing,sub_zero] at b
  exact (retained_partner time packet).trans_le (component.trans b)

def evenLattice (k : Lattice) := Even k.1 ∧ Even k.2.1 ∧ Even k.2.2

theorem doubled_gap {t m : ℝ} {v : State} (time : t ∈ Icc 0 endTime)
    (packet : Enclosure t m v) (w : State) (support : ∀ k, ¬evenLattice k → w.val k = 0) :
    2/5 < l2 (v.val-w.val) :=
  scale_separation time packet w (support _ (by simp [evenLattice,partner]))

end
end Toromi.CubicScale
