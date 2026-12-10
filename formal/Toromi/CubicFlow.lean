import Toromi.CubicSigned
import Toromi.CubicComparison
import Toromi.CubicResidual
import Toromi.DoubledShear

namespace Toromi.CubicFlow
open Sobolev PeriodicStability PeriodicL2 SuccessorProcedure SuccessorBudget
open CubicReference FixedReceiver ThirdInput SignedObservable Set
noncomputable section

/-- Translate only the reference clock. The first component of the pair still
satisfies the exact unforced equation from its own incoming field. -/
def strongPair (clock : ℝ) {u : ℝ → Coeffs} {U : ℝ → Hilbert} {s : ℝ}
    (d : SuccessorStrong.ExactAt u U s) : StrongPairAt U (fun r => reference 3 (clock+r)) s 1 where
  ref := CubicReference.ref (clock+s)
  err := u s - CubicReference.ref (clock+s)
  ref_admissible := reference_admissible _
  err_admissible := SuccessorStrong.admissible_sub d.legal (reference_admissible _)
  ref5 := reference_regular 5 _
  err5 := SuccessorStrong.regular_sub d.spatial (reference_regular 5 _)
  exact_mode k := by rw [add_sub_cancel]; exact d.mode k
  reference_mode := reference_mode 3 _
  du := d.du
  dv := velocity 3 _
  residual := CubicReference.residual 3 _
  du_right := d.right
  dv_right := by
    have shift : HasDerivAt (fun r : ℝ => clock+r) 1 s := (hasDerivAt_id s).const_add clock
    simpa only [Function.comp_def,one_smul] using ((reference_derivative 3 (clock+s)).scomp s shift).hasDerivWithinAt
  exact_equation k := by rw [add_sub_cancel]; exact d.equation k
  reference_equation := residue_equation _

private def energy (v : State) (clock s : ℝ) :=
  ‖unweight (hilbert3 (PeriodicIVP.flow.value v s)-reference 3 (clock+s))‖^2

private theorem energy_eq (v : State) (clock s : ℝ) :
    energy v clock s = (l2 ((PeriodicIVP.flow.value v s).val-ref (clock+s)))^2 := by
  let q := PeriodicIVP.flow.value v s
  have mode (k) : (hilbert3 q-reference 3 (clock+s)) k = weighted 3 (q.val-ref (clock+s)) k := by
    change weighted 3 q.val k-reference 3 (clock+s) k = _
    simp [reference_mode,weighted,smul_sub]
  exact congrArg (fun x : ℝ => x^2) (unweight_norm (a := q.val-ref (clock+s))
    (SuccessorStrong.admissible_sub q.property.1 (reference_admissible _)).1 mode)

private theorem energy_prefix (v : State) {t h K : ℝ} (t0 : 0 ≤ t) (h0 : 0 ≤ h)
    (window : t+h ≤ endTime) (life : before (PeriodicIVP.flow.limit v) h)
    (defect : ∀ {r}, r ∈ Icc 0 endTime → ‖unweight (CubicReference.residual 3 r)‖ ≤ K*r^3) :
    ContinuousOn (energy v t) (Icc 0 h) ∧ ∀ s ∈ Ico 0 h, ∃ d,
      HasDerivWithinAt (energy v t) d (Ioi s) s ∧
      d ≤ 2*5*energy v t s+2*(K*(t+s)^3)*Real.sqrt (energy v t s) := by
  have contU := PeriodicIVP.flow.continuous3 v h h0 life
  have contV : Continuous (reference 3) := continuous_iff_continuousAt.mpr
    (fun r => (reference_derivative 3 r).continuousAt)
  have cv : Continuous (fun r : ℝ => reference 3 (t+r)) := contV.comp (continuous_const.add continuous_id)
  refine ⟨((unweight.continuous.comp_continuousOn (contU.sub cv.continuousOn)).norm).pow 2,?_⟩
  intro s hs
  have alive : before (PeriodicIVP.flow.limit v) s := fun m hm => hs.2.trans (life m hm)
  let pair := strongPair t (PeriodicIVP.flow.equation v s hs.1 alive)
  have bounds : t+s ∈ Icc 0 endTime := ⟨add_nonneg t0 hs.1,(add_le_add le_rfl hs.2.le).trans window⟩
  obtain ⟨sums,gradientBound⟩ := gradient bounds
  obtain ⟨d,der,est⟩ := strong_energy_at_bound pair sums gradientBound (defect bounds)
  refine ⟨d,der,?_⟩
  simpa only [energy,Real.sqrt_sq (norm_nonneg _)] using est

/-- Propagate an absolute-clock quartic barrier from an incoming field. The
defect and supersolution budget determine which radius is available. -/
theorem shifted_quartic (v : State) {t h K R : ℝ} (t0 : 0 ≤ t) (h0 : 0 ≤ h)
    (window : t+h ≤ endTime) (life : before (PeriodicIVP.flow.limit v) h)
    (radius : 0 ≤ R) (defect : ∀ {r}, r ∈ Icc 0 endTime →
      ‖unweight (CubicReference.residual 3 r)‖ ≤ K*r^3)
    (budget : 5*R*(t+h)+K ≤ 4*R) (init : l2 (v.val-ref t) ≤ R*t^4) :
    l2 ((PeriodicIVP.flow.value v h).val-ref (t+h)) ≤ R*(t+h)^4 := by
  obtain ⟨cont,law⟩ := energy_prefix v t0 h0 window life defect
  have initial : energy v t 0 ≤ (R*(t+0)^4)^2 := by
    rw [energy_eq,PeriodicIVP.flow.initial,add_zero]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) init _
  have deriv (s : ℝ) : HasDerivAt (fun x : ℝ => R*(t+x)^4) (4*R*(t+s)^3) s := by
    convert! ((((hasDerivAt_id s).const_add t).fun_pow 4).const_mul R) using 1
    simp only [id_eq]
    ring_nf
  have super (s : ℝ) (hs : s ∈ Ico 0 h) :
      5*(R*(t+s)^4)+K*(t+s)^3 ≤ 4*R*(t+s)^3 := by
    have at_s : 5*R*(t+s)+K ≤ 4*R := by
      nlinarith only [budget,mul_nonneg radius (sub_nonneg.mpr hs.2.le)]
    nlinarith only [mul_le_mul_of_nonneg_right at_s (pow_nonneg (add_nonneg t0 hs.1) 3)]
  have estimate := CubicComparison.squared h0 cont initial law (fun s _ => mul_nonneg radius (by positivity)) deriv super
  rw [energy_eq] at estimate
  exact le_of_sq_le_sq estimate (mul_nonneg radius (by positivity))

/-- A received quartic error can be spent again on a later prefix, with its
absolute reference clock and every coefficient of the incoming field preserved. -/
theorem shifted_l2 (v : State) {t h : ℝ} (t0 : 0 ≤ t) (h0 : 0 ≤ h)
    (window : t+h ≤ endTime) (life : before (PeriodicIVP.flow.limit v) h)
    (init : l2 (v.val-ref t) ≤ 391*t^4) :
    l2 ((PeriodicIVP.flow.value v h).val-ref (t+h)) ≤ 391*(t+h)^4 := by
  apply shifted_quartic v t0 h0 window life (by norm_num) (fun time => residue_bound time) _ init
  linarith [window.trans end_small]

theorem original_life {t : ℝ} (ht : t ≤ endTime) : before (PeriodicIVP.flow.limit SameSolution.original) t := by
  intro m hm
  have bound : endTime ≤ 3*tau := by norm_num [endTime,tau,duration]
  exact (ht.trans bound).trans_lt (DoubledShear.interval.1 m hm)

theorem original_l2_exp {t : ℝ} (ht : t ∈ Icc 0 endTime) :
    l2 ((DoubledShear.u t).val-ref t) ≤ Real.exp (5*t)*(782*t^4/4) := by
  have w : 0+t ≤ endTime := by simpa only [zero_add] using ht.2
  obtain ⟨cont,law⟩ := energy_prefix SameSolution.original (le_refl 0) ht.1 w (original_life ht.2) (fun time => residue_bound time)
  have same : SameSolution.original.val = ref 0 := ref_zero.symm
  have start : energy SameSolution.original 0 0 = 0 := by
    rw [energy_eq,PeriodicIVP.flow.initial,zero_add,same,sub_self]
    simp [l2,Sobolev.totalSize]
  have result := CubicComparison.exponential ht.1 cont start (by simpa only [zero_add] using law)
  rw [energy_eq,zero_add] at result
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp result

theorem exponential_budget {t : ℝ} (ht : t ∈ Icc 0 endTime) :
    Real.exp (5*t)*(782*t^4/4) ≤ 391*t^4 := by
  have small := ht.2.trans end_small
  have line := Real.add_one_le_exp (-(5*t))
  rw [Real.exp_neg] at line
  have lower : 1/2 ≤ (Real.exp (5*t))⁻¹ := by linarith only [line,small]
  have product := mul_le_mul_of_nonneg_right lower (Real.exp_pos (5*t)).le
  rw [inv_mul_cancel₀ (Real.exp_ne_zero _)] at product
  have upper : Real.exp (5*t) ≤ 2 := by linarith only [product]
  nlinarith only [mul_le_mul_of_nonneg_right upper (pow_nonneg ht.1 4)]

theorem original_l2 {t : ℝ} (ht : t ∈ Icc 0 endTime) :
    l2 ((DoubledShear.u t).val-ref t) ≤ 391*t^4 := (original_l2_exp ht).trans (exponential_budget ht)

/-- Work is an ordered, projected bilinear reading. Only its difference from the
named cubic centre is estimated in absolute value. -/
theorem rate_error (v : State) {t : ℝ} (ht : t ∈ Icc 0 endTime)
    (close : l2 (v.val-ref t) ≤ 391*t^4) : |rateAt v.val-rateAt (ref t)| ≤ 5083*t^4 := by
  let E := l2 (v.val-ref t)
  have E0 : 0 ≤ E := Real.sqrt_nonneg _
  have small := ht.2.trans end_small
  have tiny : E ≤ 1/10 := close.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ht.1 small 4) (by norm_num : (0:ℝ) ≤ 391)).trans (by norm_num))
  have disc := discrepancy n direction direction_geometry.1 direction_geometry.2
    v.property.1 (reference_admissible t) v.property.2 (reference_regular 5 t)
  have price : 5*(2*l2 (ref t)+E) ≤ 13 := by linarith only [reference_size ht,tiny]
  calc _ ≤ 5*(2*l2 (ref t)+E)*E := disc
       _ ≤ 13*E := mul_le_mul_of_nonneg_right price E0
       _ ≤ 13*(391*t^4) := mul_le_mul_of_nonneg_left close (by norm_num)
       _ = _ := by ring

theorem rate_from_error (v : State) {t : ℝ} (ht : t ∈ Icc 0 endTime)
    (close : l2 (v.val-ref t) ≤ 391*t^4) : t^3/32 ≤ rateAt v.val := by
  have low := (abs_le.mp (rate_error v ht close)).1
  have room : 5083*t ≤ 5/32 := by linarith only [ht.2.trans end_small]
  nlinarith only [low,reference_rate_lower ht,mul_le_mul_of_nonneg_right room (pow_nonneg ht.1 3)]

theorem original_rate {t : ℝ} (ht : t ∈ Icc 0 endTime) :
    t^3/32 ≤ rateAt (DoubledShear.u t).val := rate_from_error _ ht (original_l2 ht)

/-- Integrate the full signed work on the original trajectory. The heat
kernel starts at the actual opening datum, whose reading is exactly zero. -/
theorem original_reading {t : ℝ} (ht : t ∈ Icc 0 endTime) :
    t^4/256 ≤ quadrature direction ((DoubledShear.u t).val n) := by
  have life : before (PeriodicIVP.flow.limit SameSolution.original) (0+t) := by simpa only [zero_add] using original_life ht.2
  let heat (r : ℝ) := Real.exp (-(t-r)*length n^2)
  have ci : Continuous (fun r : ℝ => heat r*(r^3/32)) := by dsimp [heat]; fun_prop
  have res := duhamel_lower SameSolution.original n direction (start := 0) (by norm_num) ht.1 life
    (fun r => r^3/32) (ci.intervalIntegrable ..) (fun r hr => by
      simpa only [zero_add,DoubledShear.u,ThirdInput.rateAt] using original_rate ⟨hr.1,hr.2.trans ht.2⟩)
  have initial : SameSolution.original.val n = 0 := EndpointConversion.coefficients_zero _ _ CubicData.empty_receiver.1
  simp only [zero_add,PeriodicIVP.flow.initial,initial,map_zero,mul_zero,sub_zero] at res
  have integral : (∫ r in (0:ℝ)..t, (1/64:ℝ)*r^3) = t^4/256 := by
    rw [intervalIntegral.integral_const_mul,integral_pow]; norm_num; ring
  have lower : (∫ r in (0:ℝ)..t, (1/64:ℝ)*r^3) ≤ ∫ r in (0:ℝ)..t, heat r*(r^3/32) := by
    apply intervalIntegral.integral_mono_on ht.1 (Continuous.intervalIntegrable (by fun_prop) ..) (ci.intervalIntegrable ..)
    intro r hr
    have e := Real.add_one_le_exp (-(t-r)*length n^2)
    have half : 1/2 ≤ heat r := by
      dsimp [heat]
      apply le_trans _ e
      rw [receiver_frequency]
      linarith only [ht.2.trans end_small,hr.1]
    nlinarith only [mul_le_mul_of_nonneg_right half (pow_nonneg hr.1 3)]
  rw [integral] at lower
  exact lower.trans res

/-- The normalized real cosine reading of the y−z velocity on the original field,
with its complete projected nonlinear forcing certified along the same flow. -/
theorem original {t : ℝ} (ht : t ∈ Icc 0 endTime) :
    t^3/32 ≤ rateAt (DoubledShear.u t).val ∧
    t^4/256 ≤ (DoubledShear.coefficient t 1 n - DoubledShear.coefficient t 2 n).re := by
  refine ⟨original_rate ht,?_⟩
  simpa only [DoubledShear.coefficient_eq,←direction_read] using original_reading ht

end
end Toromi.CubicFlow
