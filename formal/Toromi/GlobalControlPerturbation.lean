import Toromi.GlobalControlComparison
import Toromi.GlobalControlPrimitive

namespace Toromi.GlobalControl
open Set Real MeasureTheory
noncomputable section

private theorem exponential_cap : exp 25 ≤ 3^25 := by
  have h := add_one_le_exp (-(1/8 : ℝ))
  rw [exp_neg,←one_div,le_div_iff₀ (exp_pos _)] at h
  have small : exp (1/8) ≤ 8/7 := by linarith only [h]
  have one : exp 1 ≤ 3 := calc
    exp 1 = exp (1/8)^8 := by convert exp_nat_mul (1/8) 8 using 2; norm_num
    _ ≤ (8/7:ℝ)^8 := pow_le_pow_left₀ (exp_pos _).le small _
    _ ≤ _ := by norm_num
  have many : exp 25 = (exp 1)^25 := by simpa only [Nat.cast_ofNat,mul_one] using exp_nat_mul 1 25
  exact many.trans_le (pow_le_pow_left₀ (exp_pos _).le one 25)

/-- On any existing prefix, the integrated projected difference inequality
controls the discrepancy and dissipation. No derivatives of Fourier norms
or of x occur in the hypotheses, including at coefficient zeros. -/
theorem perturbation_prefix {x y z A : ℝ → ℝ} {T : ℝ} (t0 : 0≤T)
    (yc : ContinuousOn y (Icc 0 T)) (zc : ContinuousOn z (Icc 0 T)) (ac : ContinuousOn A (Icc 0 T))
    (xpos : ∀ t ∈ Icc 0 T, 0≤x t) (zpos : ∀ t ∈ Icc 0 T, 0≤z t)
    (interp : ∀ t ∈ Icc 0 T, (y t)^2 ≤ x t*z t)
    (init : x 0 ≤ 1/2^44)
    (budget : ∀ t ∈ Icc 0 T, (∫ s in 0..t,(A s)^2) ≤ 90)
    (law : ∀ t ∈ Icc 0 T, x t+(∫ s in 0..t,z s) ≤ x 0+∫ s in 0..t,A s*y s+(y s)^2/2) :
    x T+(1/20)*(∫ s in 0..T,z s) < 1/20 ∧ (∫ s in 0..T,(y s)^2) < 1/20 := by
  let F (s : ℝ) := A s*y s+(y s)^2/2
  have cf : ContinuousOn F (Icc 0 T) := (ac.mul yc).add ((yc.pow 2).div_const 2)
  obtain ⟨U,u0,cu,ud,cap⟩ := integrated_primitive (c := 1/20) t0 cf zc law
  let Q (s : ℝ) := (5/18)*(A s)^2
  let q := IccExtend t0 (fun r : Icc 0 T => Q r)
  have cq : Continuous q := (continuousOn_iff_continuous_domRestrict.mp ((ac.pow 2).const_mul (5/18))).Icc_extend'
  have agree (r : ℝ) (hr : r ∈ Icc 0 T) : q r = Q r := IccExtend_of_mem t0 _ hr
  let P (r : ℝ) := ∫ s in 0..r,q s
  have pd (r : ℝ) : HasDerivAt P (q r) r := intervalIntegral.integral_hasDerivAt_right
    (cq.intervalIntegrable 0 r) cq.stronglyMeasurable.stronglyMeasurableAtFilter cq.continuousAt
  have psize (r : ℝ) (hr : r ∈ Icc 0 T) : P r ≤ 25 := by
    have eq : P r = ∫ s in 0..r,Q s := intervalIntegral.integral_congr (by
      rw [uIcc_of_le hr.1]; exact fun s hs => agree s ⟨hs.1,hs.2.trans hr.2⟩)
    rw [eq,show (∫ s in 0..r,Q s) = (5/18)*(∫ s in 0..r,(A s)^2) from intervalIntegral.integral_const_mul ..]
    linarith only [budget r hr]
  let ε : ℝ := (1/2^44)/(100*(1+T))
  have ep : 0<ε := by dsimp [ε]; positivity
  let b (r : ℝ) := 1/2^44+ε*r
  let B (r : ℝ) := b r*exp (P r)
  let slope (r : ℝ) := ε*exp (P r)+B r*q r
  have bd (r : ℝ) : HasDerivAt B (slope r) r := by
    have db : HasDerivAt b ε r := by simpa only [b,mul_one,id_eq] using (((hasDerivAt_id r).const_mul ε).const_add (1/2^44))
    convert! db.mul (pd r).exp using 1
    dsimp [slope,B]; ring
  have bsize (r : ℝ) (hr : r ∈ Icc 0 T) : B r < 1/20 := by
    have debt : ε*(1+T) = (1/2^44)/100 := by dsimp [ε]; field_simp
    have price : b r ≤ 101/(100*2^44) := by
      dsimp [b]; linarith only [debt,mul_le_mul_of_nonneg_left (show r ≤ 1+T by linarith only [hr.2]) ep.le]
    exact (mul_le_mul price ((exp_le_exp.mpr (psize r hr)).trans exponential_cap) (exp_pos _).le (by norm_num)).trans_lt (by norm_num)
  have cap0 (s : ℝ) (hs : s ∈ Icc 0 T) : x s ≤ U s := by
    apply le_trans _ (cap s hs)
    linarith only [positive_integral hs zpos]
  have barrier : ∀ t ∈ Icc 0 T, U t ≤ B t := by
    intro t ht
    apply image_le_of_deriv_right_lt_deriv_boundary cu.continuousOn ud _ bd _ ht
    · simpa [B,b,P,u0] using init
    · intro s hs hit
      have full : s ∈ Icc 0 T := ⟨hs.1,hs.2.le⟩
      have xb := (cap0 s full).trans_eq hit
      have small : x s ≤ 1/10 := xb.trans ((bsize s full).le.trans (by norm_num))
      have paid := perturbation_price (A := A s) (d := F s-z s) (xpos s full) (zpos s full) small (interp s full) (by simp [F])
      have coeff : 0 ≤ Q s := mul_nonneg (by norm_num) (sq_nonneg _)
      dsimp only [slope]
      rw [agree s full]
      have gain := mul_pos ep (exp_pos (P s))
      have bound := mul_le_mul_of_nonneg_right xb coeff
      dsimp only [Q] at *
      linarith only [paid,gain,bound]
  have room (s : ℝ) (hs : s ∈ Icc 0 T) := (cap s hs).trans_lt ((barrier s hs).trans_lt (bsize s hs))
  have endT := room T ⟨t0,le_rfl⟩
  refine ⟨endT,?_⟩
  have zsmall : (∫ s in 0..T,z s) < 1 := by linarith only [endT,xpos T ⟨t0,le_rfl⟩]
  have bound := intervalIntegral.integral_mono_on (μ := volume) t0 ((yc.pow 2).intervalIntegrable_of_Icc t0)
    ((zc.const_mul (1/20)).intervalIntegrable_of_Icc t0) (fun s hs => (interp s hs).trans
      (mul_le_mul_of_nonneg_right (((cap0 s hs).trans (barrier s hs)).trans (bsize s hs).le) (zpos s hs)))
  change (∫ s in 0..T,(y s)^2) ≤ ∫ s in 0..T,(1/20)*z s at bound
  rw [intervalIntegral.integral_const_mul] at bound
  linarith only [bound,zsmall]

end
end Toromi.GlobalControl
