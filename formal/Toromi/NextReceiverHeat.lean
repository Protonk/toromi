import Toromi.NextReceiverBase

namespace Toromi.NextReceiver
open Sobolev PeriodicStability FixedReceiver SignedObservable SuccessorProcedure CubicReference
open Set MeasureTheory
noncomputable section

/-- An elapsed-time receipt inherits the actual incoming sine reading with its
heat factor. The absolute reference clock enters only in the integrated rate. -/
theorem heat_increment (v : State) {b h : ℝ} (b0 : 0 ≤ b) (h0 : 0 ≤ h)
    (window : b+h ≤ endTime) (life : before (PeriodicIVP.flow.limit v) h)
    (rates : ∀ r ∈ Icc 0 h, (b+r)^4/20 ≤ rate (PeriodicIVP.flow.value v r).val) :
    ((b+h)^5-b^5)/200 ≤ Y ((PeriodicIVP.flow.value v h).val m) -
      Real.exp (-17*h)*Y (v.val m) := by
  let heat (r : ℝ) := Real.exp (-(h-r)*17)
  have ci : Continuous (fun r : ℝ => heat r*((b+r)^4/20)) := by dsimp [heat]; fun_prop
  have res := duhamel_lower v m test (start := 0) (by norm_num) h0 (by simpa using life)
    (fun r => (b+r)^4/20) (by simpa [heat,frequency] using (ci.intervalIntegrable (μ := volume) 0 h)) (fun r hr => by simpa [rate,Y] using rates r hr)
  simp only [zero_add,PeriodicIVP.flow.initial,frequency,show -h*17 = -17*h by ring] at res
  have deriv (r : ℝ) : HasDerivAt (fun r : ℝ => (b+r)^5/200) ((b+r)^4/40) r := by
    convert! (((hasDerivAt_id r).const_add b).fun_pow 5).div_const (200:ℝ) using 1
    simp only [id_eq]
    ring_nf
  have integral : (∫ r in (0:ℝ)..h, (b+r)^4/40) = ((b+h)^5-b^5)/200 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => deriv r)
      (Continuous.intervalIntegrable (by fun_prop) ..)]
    simp only [add_zero]
    ring
  rw [← integral]
  apply le_trans _ res
  apply intervalIntegral.integral_mono_on h0 (Continuous.intervalIntegrable (by fun_prop) ..) (ci.intervalIntegrable ..)
  intro r hr
  have half : 1/2 ≤ heat r := by
    dsimp [heat]
    apply le_trans _ (Real.add_one_le_exp _)
    linarith only [window,end_small,b0,hr.1]
  nlinarith only [mul_le_mul_of_nonneg_right half (pow_nonneg (add_nonneg b0 hr.1) 4)]

/-- The absolute sine bound restarts when the incoming sine bound is included. -/
theorem absolute_reading (v : State) {b h : ℝ} (b0 : 0 ≤ b) (h0 : 0 ≤ h)
    (window : b+h ≤ endTime) (life : before (PeriodicIVP.flow.limit v) h)
    (initial : b^5/200 ≤ Y (v.val m))
    (rates : ∀ r ∈ Icc 0 h, (b+r)^4/20 ≤ rate (PeriodicIVP.flow.value v r).val) :
    (b+h)^5/200 ≤ Y ((PeriodicIVP.flow.value v h).val m) := by
  let weight (x : ℝ) := Real.exp (-(h-x)*17)
  let bound (x : ℝ) := (5*(b+x)^4+17*(b+x)^5)/200
  have continuous : Continuous (fun x => weight x*bound x) := by dsimp [weight,bound]; fun_prop
  have cmp := duhamel_lower v m test (start := 0) (T := h) (by norm_num) h0
    (by simpa only [zero_add] using life) bound (by simpa only [frequency] using continuous.intervalIntegrable 0 h)
    (fun x hx => by
      simp only [zero_add]
      apply le_trans _ (rates x hx)
      have small : 17*(b+x) ≤ 5 := by linarith only [window,hx.2,end_small]
      dsimp [bound]
      nlinarith only [mul_le_mul_of_nonneg_right small (pow_nonneg (add_nonneg b0 hx.1) 4)])
  simp only [zero_add,PeriodicIVP.flow.initial,frequency] at cmp
  have primitive (x : ℝ) : HasDerivAt (fun y => weight y*((b+y)^5/200)) (weight x*bound x) x := by
    have he : HasDerivAt weight (weight x*17) x := by
      dsimp only [weight]
      convert! (((((hasDerivAt_id x).const_sub h).neg).mul_const 17).exp) using 1
      simp
    have hp := (((hasDerivAt_id x).const_add b).fun_pow 5).div_const (200:ℝ)
    convert! he.mul hp using 1
    dsimp [bound]
    ring
  have integ := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := h) (fun x _ => primitive x)
    (continuous.intervalIntegrable ..)
  have pay := mul_le_mul_of_nonneg_left initial (Real.exp_pos (-(h-0)*17)).le
  have atEnd : weight h = 1 := by simp [weight]
  rw [atEnd,one_mul,add_zero] at integ
  change (∫ r in (0:ℝ)..h, weight r*bound r) ≤ _ at cmp
  rw [integ] at cmp
  change (b+h)^5/200 ≤ quadrature test _
  simp only [weight,Y,sub_zero] at pay cmp
  linarith only [pay,cmp]

end
end Toromi.NextReceiver
