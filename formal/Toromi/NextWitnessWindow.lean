import Toromi.NextWitnessMotion

namespace Toromi.NextWitness
open Sobolev PeriodicStability EndpointConversion OpeningPolynomial PeriodicL2 FixedReceiver SuccessorBudget
open Set SuccessorProcedure SignedObservable MeasureTheory
noncomputable section
private theorem product_read (U V : Poly) : NextReceiver.Y (coefficients (Sparse.B U V) NextReceiver.m) =
    (readB U V : ℝ) := by
  rw [NextReceiver.Y_eq]
  change ((packed (coeff (Sparse.B U V) m) 2)-(packed (coeff (Sparse.B U V) m) 1)).im = _
  rw [Sparse.at_B]
  simp [packed,Interpretation.component,Interpretation.embed,readB,Y]

private theorem center_rate (b : Bool) (s : ℝ) :
    NextReceiver.rate (Affine.field b s) = (readB (snapshot b) (snapshot b):ℝ) +
      s*((readB (snapshot b) Affine.J : ℝ)+(readB Affine.J (snapshot b):ℝ)) +
      s^2*(readB Affine.J Affine.J : ℝ) := by
  simp only [NextReceiver.rate,Affine.product,map_add,map_smul,smul_eq_mul,product_read]

private theorem center_size (b : Bool) {s : ℝ} (hs : s ∈ Icc 0 duration) : l2 (Affine.field b s) ≤ 5 := by
  have normrow (p : Poly) := (weighted_norm (row 0 p) (fun _ => rfl)).trans_le (finite_majorant 0 p)
  have v := (normrow (snapshot b)).trans (by exact_mod_cast (Affine.bounds b).1 : _ ≤ (4:ℝ))
  have j := (normrow Affine.J).trans (by exact_mod_cast (Affine.bounds b).2.2.1 : _ ≤ (11:ℝ))
  have p0 : profile 0 (Affine.field b s) = fun k => ‖Affine.field b s k‖ := by funext k; simp [profile]
  have eq := weighted_norm (Affine.curve b 0 s) (Affine.modes b 0 s)
  change ‖Affine.curve b 0 s‖ = totalSize (profile 0 (Affine.field b s)) at eq
  rw [p0] at eq
  change totalSize _ ≤ _
  rw [←eq]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
  have small := hs.2.trans (by norm_num [duration,tau] : duration ≤ 1/11)
  linarith only [v,mul_le_mul_of_nonneg_left j hs.1,small]

private theorem rate_variation (b : Bool) {s : ℝ} (ht : s ∈ Icc 0 duration) :
    |NextReceiver.rate (PeriodicIVP.flow.value (state b) s).val -
      (readB (snapshot b) (snapshot b):ℝ)| ≤ tau^4/100 := by
  let u := PeriodicIVP.flow.value (state b) s
  let A := Affine.field b s
  let E := l2 (u.val-A)
  have e0 : 0 ≤ E := Real.sqrt_nonneg _
  have h := discrepancy NextReceiver.m NextReceiver.test NextReceiver.perpendicular NextReceiver.price
    u.property.1 (Affine.legal b s) u.property.2 (Affine.reg b 5 s)
  change |NextReceiver.rate u.val-NextReceiver.rate A| ≤ 6*(2*l2 A+E)*E at h
  have e : E ≤ (3/10^9)*duration := (Affine.motion b ht).trans (mul_le_mul_of_nonneg_left ht.2 (by norm_num))
  have small : E ≤ 1 := e.trans (by norm_num [duration,tau])
  have price : 6*(2*l2 A+E) ≤ 66 := by linarith only [center_size b ht,small]
  have diff := h.trans ((mul_le_mul_of_nonneg_right price e0).trans (mul_le_mul_of_nonneg_left e (by norm_num)))
  have cross : |(readB (snapshot b) Affine.J:ℝ)+(readB Affine.J (snapshot b):ℝ)| ≤ 1/10^7 := by
    have q := (Rat.cast_le (K := ℝ)).mpr (Affine.slope_rate b).1
    push_cast at q
    exact q
  have tail : |(readB Affine.J Affine.J : ℝ)| ≤ 1000 := by exact_mod_cast (Affine.slope_rate b).2
  have ac : |NextReceiver.rate A - (readB (snapshot b) (snapshot b):ℝ)| ≤ duration*(1/10^7) + duration^2*1000 := by
    rw [show NextReceiver.rate A = _ from center_rate b s]
    rw [show ∀ a b c : ℝ, a+b+c-a=b+c by intros; ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg (sq_nonneg s)]
    exact add_le_add (mul_le_mul ht.2 cross (abs_nonneg _) (ht.1.trans ht.2))
      (mul_le_mul (pow_le_pow_left₀ ht.1 ht.2 2) tail (abs_nonneg _) (sq_nonneg _))
  exact (abs_sub_le _ (NextReceiver.rate A) _).trans ((add_le_add diff ac).trans (by norm_num [duration,tau]))

theorem window_rates {s : ℝ} (ht : s ∈ Icc 0 duration) :
    tau^4/16 ≤ NextReceiver.rate (PeriodicIVP.flow.value (state true) s).val ∧
    NextReceiver.rate (PeriodicIVP.flow.value (state false) s).val ≤ -tau^4/16 := by
  have p := (abs_le.mp (rate_variation true ht)).1
  have n := (abs_le.mp (rate_variation false ht)).2
  have first : (1/16+1/100)*tau^4 < (readB (snapshot true) (snapshot true):ℝ) ∧
      (readB (snapshot false) (snapshot false):ℝ) < -(1/16+1/100)*tau^4 := by
    have t : (ProducedMode.tau:ℝ) = tau := by norm_num [ProducedMode.tau,tau]
    have p := (Rat.cast_lt (K := ℝ)).mpr initial_margin.1
    have n := (Rat.cast_lt (K := ℝ)).mpr initial_margin.2
    push_cast at p n
    rw [t] at p n
    exact ⟨p,n⟩
  constructor <;> linarith only [p,n,first.1,first.2]

private theorem integrate_sign (b : Bool) (w : CVec) {s : ℝ} (hs : s ∈ Icc 0 duration)
    (h : ∀ r ∈ Icc 0 s, tau^4/16 ≤ quadrature w (bilinear
      (PeriodicIVP.flow.value (state b) r).val (PeriodicIVP.flow.value (state b) r).val NextReceiver.m)) :
    s*tau^4/32 ≤ quadrature w ((PeriodicIVP.flow.value (state b) s).val NextReceiver.m) := by
  let heat (r : ℝ) := Real.exp (-(s-r)*length NextReceiver.m^2)
  have ci : Continuous (fun r : ℝ => heat r*(tau^4/16)) := by dsimp [heat]; fun_prop
  have live : before (PeriodicIVP.flow.limit (state b)) s := fun m hm => hs.2.trans_lt (Affine.life b m hm)
  have d := duhamel_lower (state b) NextReceiver.m w (start := 0) (by norm_num) hs.1
    (by simpa using live) (fun _ => tau^4/16) (ci.intervalIntegrable ..)
    (fun r hr => by simpa only [zero_add] using h r hr)
  simp only [zero_add,PeriodicIVP.flow.initial,empty_receiver,map_zero,mul_zero,sub_zero] at d
  have low : (∫ _ : ℝ in 0..s, tau^4/32) ≤ ∫ r in (0:ℝ)..s, heat r*(tau^4/16) := by
    apply intervalIntegral.integral_mono_on hs.1 (continuous_const.intervalIntegrable ..) (ci.intervalIntegrable ..)
    intro r hr
    have half : 1/2 ≤ heat r := by
      dsimp [heat]
      apply le_trans _ (Real.add_one_le_exp _)
      rw [NextReceiver.frequency]
      have small := hs.2
      norm_num [duration,tau] at small
      linarith only [small,hr.1]
    nlinarith only [mul_le_mul_of_nonneg_right half (pow_nonneg (by norm_num [tau] : 0 ≤ tau) 4)]
  have le := low.trans d
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_div_assoc] using le

theorem window_readings {s : ℝ} (hs : s ∈ Icc 0 duration) :
    s*tau^4/32 ≤ NextReceiver.Y ((PeriodicIVP.flow.value (state true) s).val NextReceiver.m) ∧
    NextReceiver.Y ((PeriodicIVP.flow.value (state false) s).val NextReceiver.m) ≤ -s*tau^4/32 := by
  have neg (z : CVec) : quadrature (-NextReceiver.test) z = -NextReceiver.Y z := by
    change (inner ℂ (-NextReceiver.test) z).re = -(inner ℂ NextReceiver.test z).re
    simp
  refine ⟨integrate_sign true _ hs (fun r hr => (window_rates ⟨hr.1,hr.2.trans hs.2⟩).1),?_⟩
  have d := integrate_sign false (-NextReceiver.test) hs (fun r hr => by
    rw [neg]
    have n := (window_rates ⟨hr.1,hr.2.trans hs.2⟩).2
    change _ ≤ -NextReceiver.rate _
    linarith only [n])
  rw [neg] at d
  linarith only [d]

end
end Toromi.NextWitness
