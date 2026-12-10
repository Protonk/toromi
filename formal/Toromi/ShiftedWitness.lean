import Toromi.ShiftedWitnessMotion
import Toromi.NextWitnessWindow
import Toromi.NextReceiverMargins
import Toromi.CubicScale

namespace Toromi.NextWitness.Shifted
open Sobolev PeriodicStability EndpointConversion CubicData CubicReference
open SuccessorBudget FixedReceiver SuccessorProcedure SignedObservable Set
noncomputable section

def g (t : ℝ) := 1-t+t^2/4+17*t^3/12

theorem background (t : ℝ) : g t = 2*((ref t) CubicScale.partner 1).re := by
  rw [CubicScale.background]; unfold g; ring

private theorem mixed_mode (b : Bool) (j : Fin 4) :
    NextReceiver.Y (coefficients (orderedCross b true (jet j.val)) NextReceiver.m) +
    NextReceiver.Y (coefficients (orderedCross b false (jet j.val)) NextReceiver.m) =
      (mixedScale b : ℝ) * (partnerDegree j.val : ℝ) := by
  have h := NextReceiver.Y_row (mixed b (jet j.val))
  rw [mixed_read,Rat.cast_mul] at h
  simpa only [mixed,OpeningPolynomial.coeff_merge,Pi.add_apply,map_add] using h

/-- Complete nonlinear work of the shifted cubic, with both orders and both
signed keys of the axial background. -/
theorem center_rate (b : Bool) (t : ℝ) :
    NextReceiver.rate (field b t) = NextReceiver.f t + tau^4*(mixedScale b : ℝ)*g t := by
  have main : NextReceiver.rate (field b t) = NextReceiver.rate (ref t) +
      tau^4*(NextReceiver.Y (cross b true t NextReceiver.m)+NextReceiver.Y (cross b false t NextReceiver.m)) := by
    simp only [NextReceiver.rate,product,map_add,map_smul,smul_eq_mul]
  have combined : NextReceiver.Y (cross b true t NextReceiver.m)+NextReceiver.Y (cross b false t NextReceiver.m) =
      (mixedScale b:ℝ)*g t := by
    have a := mixed_mode b 0
    have d := mixed_mode b 1
    have h := mixed_mode b 2
    have j := mixed_mode b 3
    norm_num [jet,partnerDegree] at a d h j
    simp only [cross,jetEval,polynomial,map_add,map_smul,smul_eq_mul,g]
    linear_combination a + t*d + t^2*h + t^3*j
  rw [main,combined,NextReceiver.reference_rate,NextReceiver.f]; ring

theorem rate_error (b : Bool) {s : ℝ} (hs : s ∈ Icc 0 duration) :
    |NextReceiver.rate (PeriodicIVP.flow.value (state b) s).val -
      NextReceiver.rate (field b (tau+s))| < tau^4/1000 := by
  let t := tau+s
  let u := PeriodicIVP.flow.value (state b) s
  let E := l2 (u.val-field b t)
  have time : t ∈ Icc 0 endTime := ⟨add_nonneg (by norm_num [tau]) hs.1,(clock hs).2⟩
  have h := NextReceiver.symmetric_discrepancy NextReceiver.m NextReceiver.test NextReceiver.perpendicular
    u.property.1 (legal b t) u.property.2 (reg b 5 t)
  change |NextReceiver.rate u.val-NextReceiver.rate (field b t)| ≤
    (length NextReceiver.m * ‖NextReceiver.test‖ / 2)*(2*l2 (field b t)+E)*E at h
  have e : E ≤ 1728*tau^6 := motion b hs
  have e0 : 0 ≤ E := Real.sqrt_nonneg _
  have e1 : E ≤ 1 := e.trans (by norm_num [tau])
  have test : length NextReceiver.m * ‖NextReceiver.test‖ / 2 ≤ 3 := by linarith only [NextReceiver.price]
  have both : 2*l2 (field b t)+E ≤ 4 := by linarith only [size b time,e1]
  have nonneg : 0 ≤ 2*l2 (field b t)+E :=
    add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) e0
  have cost := mul_le_mul_of_nonneg_right (mul_le_mul test both nonneg (by norm_num)) e0
  exact lt_of_le_of_lt (h.trans (cost.trans (mul_le_mul_of_nonneg_left e (by norm_num)))) (by norm_num [tau])

private theorem polynomials {t : ℝ} (ht : t ∈ Icc 0 endTime) :
    t^4/50 ≤ NextReceiver.f t ∧ NextReceiver.f t ≤ t^4/40 ∧
    99/100 < g t ∧ g t < 101/100 := by
  have small := ht.2.trans end_small
  have f := abs_le.mp (NextReceiver.f_error ht)
  have p := mul_le_mul_of_nonneg_right small (pow_nonneg ht.1 4)
  have g2 := pow_le_pow_left₀ ht.1 small 2
  have g3 := pow_le_pow_left₀ ht.1 small 3
  unfold g
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith only [f.1,p,pow_nonneg ht.1 4]
  · nlinarith only [f.2,p,pow_nonneg ht.1 4]
  · linarith only [small,sq_nonneg t,pow_nonneg ht.1 3]
  · linarith only [ht.1,g2,g3]

theorem window_rates {s : ℝ} (hs : s ∈ Icc 0 duration) :
    tau^4/16 ≤ NextReceiver.rate (PeriodicIVP.flow.value (state true) s).val ∧
    NextReceiver.rate (PeriodicIVP.flow.value (state false) s).val ≤ -tau^4/16 := by
  let t := tau+s
  have time : t ∈ Icc 0 endTime := ⟨add_nonneg (by norm_num [tau]) hs.1,(clock hs).2⟩
  obtain ⟨low,hi,glo,_⟩ := polynomials time
  have pos := (abs_lt.mp (rate_error true hs)).1
  have neg := (abs_lt.mp (rate_error false hs)).2
  rw [center_rate] at pos neg
  have cp : (mixedScale true:ℝ) = 5/32 := by norm_num [mixedScale]
  have cn : (mixedScale false:ℝ) = -3/32 := by norm_num [mixedScale]
  rw [cp] at pos
  rw [cn] at neg
  have tlo : tau^4 ≤ t^4 := pow_le_pow_left₀ (by norm_num [tau]) (clock hs).1 4
  have thi : t^4 ≤ 101/100*tau^4 := (pow_le_pow_left₀ time.1 time.2 4).trans (by norm_num [endTime,tau,duration])
  have gl := mul_le_mul_of_nonneg_left glo.le (show 0 ≤ tau^4 by positivity)
  dsimp only [t] at *
  constructor <;> nlinarith only [pos,neg,low,hi,tlo,thi,gl,show 0 ≤ tau^4 by positivity]

theorem window_readings {s : ℝ} (hs : s ∈ Icc 0 duration) :
    s*tau^4/32 ≤ NextReceiver.Y ((PeriodicIVP.flow.value (state true) s).val NextReceiver.m) ∧
    NextReceiver.Y ((PeriodicIVP.flow.value (state false) s).val NextReceiver.m) ≤ -s*tau^4/32 := by
  have neg (z : CVec) : quadrature (-NextReceiver.test) z = -NextReceiver.Y z := by
    change (inner ℂ (-NextReceiver.test) z).re = -(inner ℂ NextReceiver.test z).re
    simp
  refine ⟨integrate_sign true _ hs (fun r hr => (window_rates ⟨hr.1,hr.2.trans hs.2⟩).1),?_⟩
  have h := integrate_sign false (-NextReceiver.test) hs (fun r hr => by
    rw [neg]
    change _ ≤ -NextReceiver.rate _
    linarith only [(window_rates ⟨hr.1,hr.2.trans hs.2⟩).2])
  rw [neg] at h
  linarith only [h]

end
end Toromi.NextWitness.Shifted
