import Toromi.ThirdInput

namespace Toromi.CubicClock
open Sobolev SuccessorProcedure SuccessorBudget SignedObservable ThirdInput Set MeasureTheory
noncomputable section

/-- The absolute reading at the third output. -/
def measured (v : State) := quadrature direction (v.val n)

theorem heat : length n^2 = 12 := by
  rw [EndpointConversion.frequency_sq]
  norm_num [n,EndpointConversion.wave,Wave.sq]

private theorem lower_barrier (v : State) (w : CVec) {a h c : ℝ} (h0 : 0 ≤ h)
    (life : before (PeriodicIVP.flow.limit v) h) (initial : c*a^4 ≤ quadrature w (v.val n))
    (force : ∀ x ∈ Icc 0 h, c*(4*(a+x)^3+12*(a+x)^4) ≤
      quadrature w (PeriodicStability.bilinear (PeriodicIVP.flow.value v x).val (PeriodicIVP.flow.value v x).val n)) :
    c*(a+h)^4 ≤ quadrature w ((PeriodicIVP.flow.value v h).val n) := by
  let weight (x : ℝ) := Real.exp (-(h-x)*12)
  let bound (x : ℝ) := c*(4*(a+x)^3+12*(a+x)^4)
  have continuous : Continuous (fun x => weight x*bound x) := by dsimp [weight,bound]; fun_prop
  have cmp := duhamel_lower v n w (start := 0) (T := h) (by norm_num) h0
    (by simpa only [zero_add] using life) bound (by simpa only [heat] using continuous.intervalIntegrable 0 h)
    (fun x hx => by simpa only [zero_add] using force x hx)
  simp only [zero_add,PeriodicIVP.flow.initial,heat] at cmp
  have primitive : ∀ x : ℝ, HasDerivAt (fun y => weight y*(c*(a+y)^4)) (weight x*bound x) x := by
    intro x
    have he : HasDerivAt weight (weight x*12) x := by
      dsimp only [weight]
      convert! (((((hasDerivAt_id x).const_sub h).neg).mul_const 12).exp) using 1
      simp
    have hp := ((((hasDerivAt_id x).const_add a).fun_pow 4).const_mul c)
    convert! he.mul hp using 1
    dsimp [bound]
    ring
  have integ := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := h) (fun x _ => primitive x)
    (continuous.intervalIntegrable ..)
  have h0w : 0 ≤ weight 0 := (Real.exp_pos _).le
  have atEnd : weight h = 1 := by simp [weight]
  rw [atEnd,one_mul,add_zero] at integ
  change (∫ r in (0:ℝ)..h, weight r*bound r) ≤ _ at cmp
  rw [integ] at cmp
  have pay := mul_le_mul_of_nonneg_left initial h0w
  simp only [weight,sub_zero] at pay cmp
  linarith only [pay,cmp]

private theorem neg_quadrature (w z : CVec) :
    quadrature (-w) z = -(quadrature w z) := by
  change (inner ℂ (-w) z).re = -(inner ℂ w z).re
  simp

/-- Reuse the received two-sided velocity bound at its actual clock. The
production hypotheses cover the complete rate on this partial IVP. -/
theorem propagate (v : State) {a h : ℝ} (a0 : 0 ≤ a) (h0 : 0 ≤ h)
    (time : a+h ≤ 1/3) (life : before (PeriodicIVP.flow.limit v) h)
    (initial : a^4/256 ≤ measured v ∧ measured v ≤ 3*a^4/32)
    (rates : ∀ x ∈ Icc 0 h, (a+x)^3/32 ≤ rateAt (PeriodicIVP.flow.value v x).val ∧
      rateAt (PeriodicIVP.flow.value v x).val ≤ 3*(a+x)^3/8) :
    (a+h)^4/256 ≤ measured (PeriodicIVP.flow.value v h) ∧
      measured (PeriodicIVP.flow.value v h) ≤ 3*(a+h)^4/32 := by
  have low := lower_barrier v direction (a := a) (c := 1/256) h0 life
    (by change _ ≤ measured v; linarith only [initial.1]) (fun x hx => by
      have small : a+x ≤ 1/3 := by linarith only [time,hx.2]
      have nonneg := pow_nonneg (add_nonneg a0 hx.1) 3
      have bound := mul_nonneg (sub_nonneg.mpr small) nonneg
      change _ ≤ rateAt _
      exact le_trans (by nlinarith only [bound] : _ ≤ (a+x)^3/32) (rates x hx).1)
  have up := lower_barrier v (-direction) (a := a) (c := -(3/32)) h0 life
    (by rw [neg_quadrature]; change _ ≤ -measured v; linarith only [initial.2]) (fun x hx => by
      rw [neg_quadrature]
      change _ ≤ -rateAt _
      nlinarith only [(rates x hx).2,pow_nonneg (add_nonneg a0 hx.1) 4])
  rw [neg_quadrature] at up
  change _ ≤ measured _ at low
  change _ ≤ -measured _ at up
  constructor <;> linarith

end
end Toromi.CubicClock
