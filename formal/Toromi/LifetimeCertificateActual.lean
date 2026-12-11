import Toromi.LifetimeCertificatePath
import Toromi.LifetimeComparisonLaw

namespace Toromi.Lifetime.Certificate
open Sobolev PeriodicStability EndpointConversion GlobalControl SuccessorProcedure Real Set
noncomputable section

theorem UnitTaper.path_initial (U : UnitTaper) : U.path 0 = U.state := by
  apply Subtype.ext
  change phi 0 • coefficients U.table = coefficients U.table
  norm_num [phi]

theorem UnitTaper.segment (U : UnitTaper) :
    Segment (observable U.state) 1 (pathWeight (fun t => wiener (U.path t).val) 256)
      (3*((U.s:ℝ)/257 + (256/513)*((U.c:ℝ)/sqrt 2))) := by
  refine ⟨(pathWeight_pos _ _).le, ?_⟩
  have h := observable_residual U.state U.path U.defect U.rate (H := 256) (by norm_num)
    U.path_regular.continuousOn U.rate_cont.continuousOn (fun t _ => U.rate_nonneg t)
    (fun t _ k => (U.path_deriv t k).hasDerivWithinAt) (fun t _ S => U.path_price t S)
  dsimp only at h
  rw [U.path_terminal,U.path_initial,sub_self] at h
  simpa only [minusOne,negativeRow,Pi.zero_apply,norm_zero,mul_zero,tsum_zero,zero_add] using
    h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left U.discounted_price (by norm_num : (0:ℝ) ≤ 3)))

theorem path_initial : path 0 = centreState := centreTaper.path_initial

theorem centre_segment :
    Segment (observable centreState) 1 (pathWeight (fun t => wiener (path t).val) 256)
      (3*((101/50)/257 + (256/513)*((401/10000)/sqrt 2))) := by
  simpa only [path, centreState, UnitTaper.state, centreTaper, Rat.cast_div, Rat.cast_ofNat] using
    centreTaper.segment

theorem centre_actual : 3/50 < observable centreState := by
  have h := (abs_le.mp centre_segment.bound).1
  have hp := pow_lower_exp (-((101/50:ℝ)^2*(256/513))) 128 (by decide) (by norm_num)
  have hp' : (127/1000:ℝ) ≤ Real.exp (-((101/50:ℝ)^2*(256/513))) := le_trans (by norm_num) hp
  have hs : (7/5:ℝ) ≤ sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hc : (256/513:ℝ)*((401/10000)/sqrt 2) ≤ 9/625 := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity : 0 < sqrt (2:ℝ))]
    linarith
  linarith [hp'.trans multiplier_lower]

theorem centre_ball_global (v : State) (h : minusOne (v.val-centreState.val) < 1/50) :
    PeriodicIVP.flow.limit v = none := by
  apply global_of_pos
  linarith [(abs_le.mp (observable_lipschitz v centreState)).1,centre_actual]

end
end Toromi.Lifetime.Certificate
