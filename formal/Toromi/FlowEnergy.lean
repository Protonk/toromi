import Toromi.CubicFlow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Toromi.FlowEnergy
open Sobolev PeriodicStability PeriodicL2 StrongRestart SuccessorProcedure Set FixedReceiver
open scoped InnerProductSpace Interval
noncomputable section

private def lowerH1 : Hilbert →L[ℝ] Hilbert :=
  lp.mapCLM 2 (fun k => (length k ^ 2)⁻¹ • ContinuousLinearMap.id ℝ CVec) zero_le_one (fun k => by
    apply (norm_smul_le ..).trans
    apply mul_le_one₀ _ (norm_nonneg _) ContinuousLinearMap.norm_id_le
    rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    by_cases hk : k = 0
    · simp [hk,length,vector,EuclideanSpace.norm_eq,Fin.sum_univ_three]
    · exact inv_le_one_of_one_le₀ (one_le_pow₀ (frequency_gap hk)))

private theorem lower_norm (v : State) : ‖lowerH1 (hilbert3 v)‖ = sizeAt 1 v.val := by
  apply weighted_norm
  intro k
  change (length k ^ 2)⁻¹ • (length k ^ 3 • v.val k) = length k ^ 1 • v.val k
  by_cases zero : length k = 0
  · simp [zero]
  · rw [smul_smul]
    congr 1
    field_simp

private def energy (v : State) (t : ℝ) := ‖unweight (hilbert3 (PeriodicIVP.flow.value v t))‖^2

private theorem energy_eq (v : State) (t : ℝ) : energy v t = (l2 (PeriodicIVP.flow.value v t).val)^2 := by
  let u := PeriodicIVP.flow.value v t
  exact congrArg (fun x : ℝ => x^2) (unweight_norm u.property.1.1 (fun _ => rfl))

private theorem heat_work (v : State) (L : Hilbert) (lm : ∀ k, L k = weighted 3 (PeriodicStability.laplacian v.val) k) :
    (inner ℂ (unweight (hilbert3 v)) (unweight L)).re = -(sizeAt 1 v.val)^2 := by
  have l0 : PeriodicStability.laplacian v.val 0 = 0 := by simp [PeriodicStability.laplacian,v.property.1.1]
  have em := unweight_modes (E := hilbert3 v) v.property.1.1 (fun _ => rfl)
  have lap := unweight_modes l0 lm
  change (∑' k, inner ℂ (unweight (hilbert3 v) k) (unweight L k)).re = _
  rw [Complex.re_tsum (lp.summable_inner ..)]
  change _ = -(Real.sqrt (∑' k, profile 1 v.val k ^ 2))^2
  rw [Real.sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _)),←tsum_neg]
  apply tsum_congr
  intro k
  rw [em,lap]
  change (inner ℂ (v.val k) (((-(length k)^2 : ℝ):ℂ) • v.val k)).re = _
  have self : (inner ℂ (v.val k) (v.val k)).re = ‖v.val k‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) (v.val k)
  rw [inner_smul_right, Complex.re_ofReal_mul,self]
  simp [profile,mul_pow]

/-- Full normalized kinetic energy derivative on the attained strong flow. -/
theorem kinetic_derivative (v : State) {t : ℝ} (ht : 0 ≤ t) (live : before (PeriodicIVP.flow.limit v) t) :
    HasDerivWithinAt (fun s => (l2 (PeriodicIVP.flow.value v s).val)^2)
      (-2 * (sizeAt 1 (PeriodicIVP.flow.value v t).val)^2) (Ici t) t := by
  let : InnerProductSpace ℝ Hilbert := InnerProductSpace.rclikeToReal ℂ Hilbert
  let d := PeriodicIVP.flow.equation v t ht live
  let u := PeriodicIVP.flow.value v t
  let L := pack 3 _ (laplacian_regular u.property.2)
  let B := pack 3 _ (bilinear_regular u.property.1.1 u.property.1.1
    (lower_order u.property.1.1 (by decide : 3 ≤ 5) u.property.2)
    (lower_order u.property.1.1 (by decide : 4 ≤ 5) u.property.2))
  have law : d.du = L+B := by
    apply lp.ext
    funext k
    change d.du k = weighted 3 (PeriodicStability.laplacian u.val) k + weighted 3 (bilinear u.val u.val) k
    rw [d.equation]
    simp [u,vectorField,weighted,smul_add]
  have adv := self_advection (E := hilbert3 u) (B := B) u.property.1 u.property.2 (fun _ => rfl) (fun _ => rfl)
  have visc := heat_work u L (fun _ => rfl)
  have deriv := (unweight.hasFDerivAt.comp_hasDerivWithinAt t d.right).norm_sq
  change HasDerivWithinAt (energy v)
    (2*(inner ℂ (unweight (hilbert3 u)) (unweight d.du)).re) (Ici t) t at deriv
  rw [law,map_add,inner_add_right,Complex.add_re,adv,visc] at deriv
  rw [show energy v = _ from funext (energy_eq v)] at deriv
  simpa only [add_zero,mul_neg,neg_mul] using deriv

/-- The loss equals twice the integral of the homogeneous H¹ norm squared.
The identity holds between any two attained clocks on the same solution. -/
theorem balance (v : State) {b t : ℝ} (hb : 0 ≤ b) (bt : b ≤ t)
    (live : before (PeriodicIVP.flow.limit v) t) :
    (l2 (PeriodicIVP.flow.value v t).val)^2 +
      2 * (∫ s in b..t, (sizeAt 1 (PeriodicIVP.flow.value v s).val)^2) =
      (l2 (PeriodicIVP.flow.value v b).val)^2 := by
  have c := (PeriodicIVP.flow.continuous3 v t (hb.trans bt) live).mono
    (show Icc b t ⊆ Icc 0 t from fun _ hx => ⟨hb.trans hx.1,hx.2⟩)
  have ce : ContinuousOn (energy v) (Icc b t) := (unweight.continuous.comp_continuousOn c).norm.pow 2
  have c1 := (lowerH1.continuous.comp_continuousOn c).norm.pow 2
  change ContinuousOn (fun s => ‖lowerH1 (hilbert3 (PeriodicIVP.flow.value v s))‖^2) (Icc b t) at c1
  simp_rw [lower_norm] at c1
  have d (s : ℝ) (hs : s ∈ Ioo b t) := (kinetic_derivative v (hb.trans hs.1.le)
    (fun m hm => hs.2.trans (live m hm))).Ioi_of_Ici
  rw [show energy v = _ from funext (energy_eq v)] at ce
  have paid := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le bt ce d
    ((continuousOn_const.mul c1).intervalIntegrable_of_Icc bt)
  rw [intervalIntegral.integral_const_mul] at paid
  linarith only [paid]

theorem nonincrease_from (v : State) {b t : ℝ} (hb : 0 ≤ b) (bt : b ≤ t)
    (live : before (PeriodicIVP.flow.limit v) t) :
    l2 (PeriodicIVP.flow.value v t).val ≤ l2 (PeriodicIVP.flow.value v b).val := by
  have paid := balance v hb bt live
  have nonneg := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) bt (fun s _ => sq_nonneg (sizeAt 1 (PeriodicIVP.flow.value v s).val))
  exact le_of_sq_le_sq (by linarith only [paid,nonneg]) (Real.sqrt_nonneg _)

theorem nonincrease (v : State) {t : ℝ} (ht : 0 ≤ t) (live : before (PeriodicIVP.flow.limit v) t) :
    l2 (PeriodicIVP.flow.value v t).val ≤ l2 v.val := by
  simpa only [PeriodicIVP.flow.initial] using nonincrease_from v le_rfl ht live

theorem original_sizes :
    (l2 SameSolution.original.val)^2 = 3/2 ∧ (sizeAt 1 SameSolution.original.val)^2 = 3 := by
  have l0 := EndpointConversion.finite_norm_sq 0 (ThreeShear.input 2)
  have l1 := EndpointConversion.finite_norm_sq 1 (ThreeShear.input 2)
  have exact0 : Collision.hsq 0 (ThreeShear.input 2) = 3/2 := by decide +kernel
  have exact1 : Collision.hsq 1 (ThreeShear.input 2) = 3 := by decide +kernel
  rw [exact0] at l0
  rw [exact1] at l1
  constructor
  · change (l2 (EndpointConversion.coefficients (ThreeShear.input 2)))^2 = _
    have eq (a : Coeffs) : profile 0 a = fun k => ‖a k‖ := by funext k; simp [profile]
    simpa only [eq,l2,Rat.cast_div,Rat.cast_ofNat] using l0
  · change totalSize (profile 1 (EndpointConversion.coefficients (ThreeShear.input 2)))^2 = _
    simpa only [Rat.cast_ofNat] using l1

/-- Every attained prefix of the doubled shear has the same integrated H¹ budget. -/
theorem original_dissipation {t : ℝ} (ht : 0 ≤ t)
    (live : before (PeriodicIVP.flow.limit SameSolution.original) t) :
    (∫ s in 0..t, (sizeAt 1 (DoubledShear.u s).val)^2) ≤ 3/4 := by
  have h := balance SameSolution.original le_rfl ht live
  rw [PeriodicIVP.flow.initial,original_sizes.1] at h
  change _ + 2 * (∫ s in 0..t, (sizeAt 1 (DoubledShear.u s).val)^2) = 3/2 at h
  linarith only [h,sq_nonneg (l2 (PeriodicIVP.flow.value SameSolution.original t).val)]

end
end Toromi.FlowEnergy
