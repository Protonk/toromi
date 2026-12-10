import Toromi.GlobalControlHeatTest
import Toromi.GlobalControlPrimitive

namespace Toromi.GlobalControl.HeatTest
open Set Real MeasureTheory
noncomputable section

private theorem heat_clock {s T : ℝ} (hT : T ≤ log 2) (hs : s ∈ Icc 0 T) : exp (-s) ∈ Icc (1/2) 1 := by
  have h := exp_le_exp.mpr (neg_le_neg (hs.2.trans hT))
  rw [exp_neg (log 2),exp_log (by norm_num : (0:ℝ)<2)] at h
  exact ⟨by simpa only [one_div] using h,exp_le_one_iff.mpr (neg_nonpos.mpr hs.1)⟩

/-- Prefix consequence of the integrated relative-Wiener estimate. The
inverse-length discrepancy and the time-integrated first moment are both paid. -/
theorem heat_prefix {x y z : ℝ → ℝ} {T : ℝ} (hT : T ∈ Icc 0 (log 2))
    (cy : ContinuousOn y (Icc 0 T)) (cz : ContinuousOn z (Icc 0 T))
    (z0 : ∀ s ∈ Icc 0 T, 0 ≤ z s)
    (interp : ∀ s ∈ Icc 0 T, (y s)^2 ≤ x s*z s) (init : x 0 ≤ 1/100)
    (law : ∀ s ∈ Icc 0 T, x s+(∫ r in 0..s, z r) ≤ x 0 +
      ∫ r in 0..s, amplitude (exp (-r))*y r+(y r)^2/2+defect (exp (-r))) :
    x T+(1/100)*(∫ r in 0..T, z r) ≤ barrier (exp (-T)) := by
  let F (s : ℝ) := amplitude (exp (-s))*y s+(y s)^2/2+defect (exp (-s))
  have hF : ContinuousOn F (Icc 0 T) := by
    dsimp [F,amplitude,defect]; fun_prop
  obtain ⟨U,start,cont,dd,cap⟩ := integrated_primitive (c := 1/100) hT.1 hF cz law
  apply (cap T ⟨hT.1,le_rfl⟩).trans
  apply image_le_of_deriv_right_lt_deriv_boundary cont.continuousOn dd _ barrier_derivative _ ⟨hT.1,le_rfl⟩
  · simpa [start,handoff.1] using init
  · intro s hs eq
    have full : s ∈ Icc 0 T := ⟨hs.1,hs.2.le⟩
    let r := exp (-s)
    let p := split r
    let A := amplitude r
    have bracket := supersolution (heat_clock hT.2 full)
    have hp : 0 < p := bracket.1
    have hA : 0 ≤ A := by dsimp [A,amplitude,r]; positivity
    have capx : x s ≤ barrier r := by
      have iz := positive_integral full z0
      linarith only [cap s full,eq,iz]
    have zz := z0 s full
    have yz := (interp s full).trans (mul_le_mul_of_nonneg_right capx zz)
    have young : A*y s ≤ p*z s + A^2*barrier r/(4*p) := by
      have e := mul_le_mul_of_nonneg_left yz (sq_nonneg A)
      have non : 0 ≤ p*z s + A^2*barrier r/(4*p) := by
        have b0 : 0 ≤ barrier r := by
          have t := heat_clock hT.2 full
          have lu := pow_le_one₀ (exp_pos (-s)).le t.2 (n := 2)
          dsimp [barrier,r]; nlinarith only [lu,sq_nonneg (1-exp (-s))]
        positivity
      by_contra! gt
      have sq := mul_self_lt_mul_self non gt
      have pos : 0 < 4*p := by positivity
      have clear := mul_lt_mul_of_pos_right sq (sq_pos_of_pos pos)
      field_simp [hp.ne'] at clear
      nlinarith only [sq_nonneg (4*p^2*z s-A^2*barrier r),
        mul_le_mul_of_nonneg_left e (sq_nonneg (4*p)),clear]
    change A*y s+(y s)^2/2+defect r-(1-1/100)*z s < speed r
    apply lt_of_le_of_lt _ bracket.2
    have d : p+barrier r/2 = 1-1/100 := by dsimp [p,split]; ring
    nlinarith only [young,yz,congrArg (· * z s) d]

/-- After reaching the heat handoff at log 2 the full, unforced Wiener
inequality for a new elapsed clock retains a fixed dissipation price forever
on every attained prefix. -/
theorem after_handoff {X Y Z : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (cy : ContinuousOn Y (Icc 0 T)) (cz : ContinuousOn Z (Icc 0 T))
    (z0 : ∀ s ∈ Icc 0 T, 0 ≤ Z s)
    (interp : ∀ s ∈ Icc 0 T, (Y s)^2 ≤ X s*Z s) (init : X 0 ≤ 1543/800)
    (law : ∀ s ∈ Icc 0 T, X s+(∫ r in 0..s, Z r) ≤ X 0 + ∫ r in 0..s, (Y r)^2/2) :
    X T+(1/32)*(∫ r in 0..T, Z r) ≤ 31/16 := by
  obtain ⟨U,start,cont,dd,cap⟩ := integrated_primitive (c := 1/32) hT ((cy.pow 2).div_const 2) cz law
  let B (s : ℝ) := 31/16-(7/800)*exp (-s)
  have der (s : ℝ) : HasDerivAt B ((7/800)*exp (-s)) s := by
    convert! (((((hasDerivAt_id s).neg).exp).const_mul (7/800)).const_sub (31/16)) using 1
    simp
  have strict (s : ℝ) (hs : s ∈ Ico 0 T) (eq : U s = B s) : (Y s)^2/2-(1-1/32)*Z s < (7/800)*exp (-s) := by
    have time : s ∈ Icc 0 T := ⟨hs.1,hs.2.le⟩
    have near := cap s time
    have iz := positive_integral time z0
    have room : X s ≤ 31/16 := by
      dsimp [B] at eq; linarith only [near,iz,eq,exp_pos (-s)]
    have pay := (interp s time).trans (mul_le_mul_of_nonneg_right room (z0 s time))
    linarith only [pay,exp_pos (-s)]
  have initial : U 0 ≤ B 0 := by rw [start]; dsimp [B]; norm_num; exact init
  have bound := image_le_of_deriv_right_lt_deriv_boundary cont.continuousOn dd initial der strict ⟨hT,le_rfl⟩
  exact (cap T ⟨hT,le_rfl⟩).trans (bound.trans (by dsimp [B]; linarith only [exp_pos (-T)]))

/-- The integrated quantity consumed by the actual H³ continuation theorem
on the initial heat-comparison segment. -/
theorem heat_budget {x y z w : ℝ → ℝ} {T : ℝ} (hT : T ∈ Icc 0 (log 2))
    (cw : ContinuousOn w (Icc 0 T)) (cz : ContinuousOn z (Icc 0 T))
    (x0 : ∀ s ∈ Icc 0 T, 0 ≤ x s) (z0 : ∀ s ∈ Icc 0 T, 0 ≤ z s) (w0 : ∀ s ∈ Icc 0 T, 0 ≤ w s)
    (interp : ∀ s ∈ Icc 0 T, (y s)^2 ≤ x s*z s)
    (triangle : ∀ s ∈ Icc 0 T, w s ≤ amplitude (exp (-s))+y s)
    (cap : ∀ s ∈ Icc 0 T, x s+(1/100)*(∫ r in 0..s, z r) ≤ barrier (exp (-s))) :
    (∫ s in 0..T, (w s)^2) ≤ 218 := by
  have bnd (s : ℝ) (hs : s ∈ Icc 0 T) : barrier (exp (-s)) ≤ 1 := by
    have clock := heat_clock hT.2 hs
    have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) clock.1 2
    have sq' := pow_le_pow_left₀ (sub_nonneg.mpr clock.2) (show 1-exp (-s) ≤ 1/2 by linarith only [clock.1]) 2
    dsimp [barrier]; linarith only [sq,sq']
  have bound (s : ℝ) (hs : s ∈ Icc 0 T) : (w s)^2 ≤ 18+2*z s := by
    have b := (cap s hs).trans (bnd s hs)
    have xs : x s ≤ 1 := by linarith only [b,positive_integral hs z0]
    have r := heat_clock hT.2 hs
    have amp : amplitude (exp (-s)) ≤ 3 := by
      dsimp [amplitude]; linarith only [r.2,pow_le_one₀ (exp_pos (-s)).le r.2 (n := 4)]
    have tri := (triangle s hs).trans (add_le_add amp (le_refl (y s)))
    have square := mul_self_le_mul_self (w0 s hs) tri
    have yy := (interp s hs).trans (mul_le_mul_of_nonneg_right xs (z0 s hs))
    nlinarith only [square,yy,sq_nonneg (y s-3)]
  have sqi := (cw.pow 2).intervalIntegrable_of_Icc (μ := volume) hT.1
  have zi := (cz.const_mul 2).intervalIntegrable_of_Icc (μ := volume) hT.1
  have ci : IntervalIntegrable (fun _ : ℝ => (18:ℝ)) volume 0 T := intervalIntegrable_const
  have price := intervalIntegral.integral_mono_on hT.1 sqi (ci.add zi) bound
  rw [intervalIntegral.integral_add ci zi,intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at price
  simp only [smul_eq_mul,sub_zero,Pi.pow_apply] at price
  have time := hT.2.trans (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
  have endpoint : T ∈ Icc 0 T := ⟨hT.1,le_rfl⟩
  linarith only [price,time,(cap T endpoint).trans (bnd T endpoint),x0 T endpoint]

theorem later_budget {X Y Z : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (cy : ContinuousOn Y (Icc 0 T)) (cz : ContinuousOn Z (Icc 0 T))
    (x0 : ∀ s ∈ Icc 0 T, 0 ≤ X s) (z0 : ∀ s ∈ Icc 0 T, 0 ≤ Z s)
    (interp : ∀ s ∈ Icc 0 T, (Y s)^2 ≤ X s*Z s)
    (cap : ∀ s ∈ Icc 0 T, X s+(1/32)*(∫ r in 0..s, Z r) ≤ 31/16) :
    (∫ s in 0..T, (Y s)^2) ≤ 124 := by
  have point (s : ℝ) (hs : s ∈ Icc 0 T) : (Y s)^2 ≤ 2*Z s := by
    have small : X s ≤ 2 := by linarith only [cap s hs,positive_integral hs z0]
    exact (interp s hs).trans (mul_le_mul_of_nonneg_right small (z0 s hs))
  have price := intervalIntegral.integral_mono_on hT ((cy.pow 2).intervalIntegrable_of_Icc (μ := volume) hT)
    ((cz.const_mul 2).intervalIntegrable_of_Icc hT) point
  rw [intervalIntegral.integral_const_mul] at price
  simp only [Pi.pow_apply] at price
  linarith only [price,cap T ⟨hT,le_rfl⟩,x0 T ⟨hT,le_rfl⟩]

end
end Toromi.GlobalControl.HeatTest
