import Toromi.NextReceiverOld

namespace Toromi.NextReceiver.Old
open Sobolev PeriodicStability EndpointConversion FixedReceiver SuccessorProcedure SuccessorBudget
open CubicReference CubicHandoff CubicClock ThirdInput SignedObservable MeasureTheory Set
noncomputable section

def u (pos : Bool) (s : ℝ) := PeriodicIVP.flow.value (state pos) s
def P (pos : Bool) (s : ℝ) := measured (u pos s)
def S (pos : Bool) (s : ℝ) := rateAt (u pos s).val

private theorem alive (pos : Bool) {s : ℝ} (hs : s ≤ duration) :
    before (PeriodicIVP.flow.limit (state pos)) s := fun m hm => hs.trans_lt (life pos m hm)

private theorem bounds (pos : Bool) {s : ℝ} (hs : s ∈ Icc 0 duration) :
    (tau+s)^3/32 ≤ S pos s ∧ S pos s ≤ 3*(tau+s)^3/8 := by
  have window : tau+s ≤ endTime := add_le_add le_rfl hs.2
  exact production _ ⟨add_nonneg (by norm_num [tau]) hs.1,window⟩
    (CubicFlow.shifted_l2 _ (by norm_num [tau]) hs.1 window (alive pos hs.2) (close pos))

private theorem positive_band {s : ℝ} (hs : s ∈ Icc 0 duration) :
    (tau+s)^4/256 ≤ P true s ∧ P true s ≤ 3*(tau+s)^4/32 := by
  have packet := CubicHandoff.advance positive_receipt (h := duration) (by norm_num [tau]) (by norm_num)
    (by norm_num [duration,tau]) le_rfl (by norm_num [duration,tau])
  exact (packet.2 s hs).1.signed

private theorem negative_reading {s : ℝ} (hs : s ∈ Icc 0 duration) : P false s < 0 := by
  let weight (r : ℝ) := Real.exp (-(s-r)*12)
  have c : Continuous (fun r => weight r*(-3*tau^3)) := by dsimp [weight]; fun_prop
  have negQ (z : CVec) : quadrature (-direction) z = -quadrature direction z := by
    change (inner ℂ (-direction) z).re = -(inner ℂ direction z).re
    simp
  have cmp := duhamel_lower (state false) n (-direction) (start := 0) (T := s) (by norm_num) hs.1
    (by simpa only [zero_add] using alive false hs.2) (fun _ => -3*tau^3)
    (by simpa only [receiver_frequency] using c.intervalIntegrable 0 s) (fun r hr => by
      simp only [zero_add,negQ]
      have bound := (bounds false ⟨hr.1,hr.2.trans hs.2⟩).2
      have le : tau+r ≤ 2*tau := by linarith only [hr.2,hs.2,show duration ≤ tau by norm_num [duration,tau]]
      have pow := pow_le_pow_left₀ (add_nonneg (by norm_num [tau]) hr.1) le 3
      change -3*tau^3 ≤ -S false r
      linarith only [bound,pow])
  simp only [zero_add,PeriodicIVP.flow.initial,negQ,receiver_frequency] at cmp
  have w0 : weight 0 = Real.exp (-s*12) := by simp [weight]
  rw [←w0] at cmp
  change (∫ r in (0:ℝ)..s, weight r*(-3*tau^3)) ≤ -P false s - weight 0*(-measured (state false)) at cmp
  have lo : (∫ _r in (0:ℝ)..s, -3*tau^3) ≤ ∫ r in (0:ℝ)..s, weight r*(-3*tau^3) := by
    apply intervalIntegral.integral_mono_on hs.1 (intervalIntegrable_const) (c.intervalIntegrable ..)
    intro r hr
    have e : weight r ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hr.2])
    nlinarith only [mul_le_mul_of_nonneg_right e (show 0 ≤ tau^3 by norm_num [tau])]
  rw [readings] at cmp
  have half : 1/2 ≤ weight 0 := by
    apply le_trans _ (Real.add_one_le_exp _)
    norm_num [duration,tau] at hs
    linarith only [hs.2]
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at lo
  have start : (amplitude false : ℝ) = -tau^4/32 := by norm_num [amplitude,ProducedMode.tau,tau]
  rw [start] at cmp
  have cost := mul_le_mul_of_nonneg_right hs.2 (show 0 ≤ 3*tau^3 by norm_num [tau])
  have startHeat := mul_le_mul_of_nonneg_right half (show 0 ≤ tau^4 by norm_num [tau])
  nlinarith only [lo.trans cmp,cost,startHeat,show 3*tau^3*duration < tau^4/64 by norm_num [tau,duration]]

/-- Throughout the common lifespan prefix, both signed readings have positive slope.
The products are the nonlinear transfers and projected energy derivatives. -/
theorem trends {s : ℝ} (hs : s ∈ Icc 0 duration) :
    0 < P true s ∧ P false s < 0 ∧
    (∀ pos, 0 < S pos s-12*P pos s) ∧
    0 < P true s*S true s ∧ P false s*S false s < 0 ∧
    0 < P true s*(S true s-12*P true s) ∧ P false s*(S false s-12*P false s) < 0 := by
  have t0 : 0 < tau+s := add_pos_of_pos_of_nonneg (by norm_num [tau]) hs.1
  have pos : 0 < P true s := (div_pos (pow_pos t0 _) (by norm_num)).trans_le (positive_band hs).1
  have neg := negative_reading hs
  have stress (b : Bool) : 0 < S b s := (div_pos (pow_pos t0 _) (by norm_num)).trans_le (bounds b hs).1
  have slope (b : Bool) : 0 < S b s-12*P b s := by
    cases b
    · linarith only [neg,stress false]
    · have tiny : 36*(tau+s) < 1 := by
        have h := hs.2; norm_num [duration,tau] at h ⊢; linarith
      have charge := mul_lt_mul_of_pos_right tiny (pow_pos t0 3)
      nlinarith only [charge,(positive_band hs).2,(bounds true hs).1]
  exact ⟨pos,neg,slope,mul_pos pos (stress true),mul_neg_of_neg_of_pos neg (stress false),
    mul_pos pos (slope true),mul_neg_of_neg_of_pos neg (slope false)⟩

theorem reading_right (b : Bool) {s : ℝ} (hs : s ∈ Icc 0 duration) :
    HasDerivWithinAt (P b) (S b s-12*P b s) (Ici s) s := by
  have d := (quadrature direction).hasFDerivAt.comp_hasDerivWithinAt s
    (OpeningWeight.coefficient_right PeriodicIVP.flow (state b) n hs.1 (alive b hs.2))
  change HasDerivWithinAt (P b) (quadrature direction (vectorField 1 (u b s).val n)) (Ici s) s at d
  simpa only [vectorField,one_smul,PeriodicStability.laplacian,receiver_frequency,map_add,map_smul,
    smul_eq_mul,P,S,measured,rateAt,sub_eq_add_neg,mul_neg,neg_mul,add_comm] using d

/-- The projected kinetic energy is one half of the squared real reading. -/
theorem energy_right (b : Bool) {s : ℝ} (hs : s ∈ Icc 0 duration) :
    HasDerivWithinAt (fun r => (P b r)^2/2) (P b s*(S b s-12*P b s)) (Ici s) s := by
  convert! ((reading_right b hs).fun_pow 2).div_const (2:ℝ) using 1
  ring

end
end Toromi.NextReceiver.Old
