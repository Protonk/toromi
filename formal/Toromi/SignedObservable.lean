import Toromi.OpeningWeightFlow
import Toromi.JoinedInteraction
import Toromi.PeriodicIVP

namespace Toromi.SignedObservable
open Sobolev PeriodicStability FixedReceiver SuccessorProcedure MeasureTheory Set
open scoped InnerProductSpace
noncomputable section

/-- The real Fourier quadrature of the test field Re(w exp(i k·x)). -/
def quadrature (w : CVec) : CVec →L[ℝ] ℝ :=
  Complex.reCLM.comp ((innerSL ℂ w).restrictScalars ℝ)

theorem projected_work (k : Lattice) (w : CVec) (perp : inner ℂ w (freq k) = 0)
    (u v : Field) (div : ∀ p, inner ℂ (freq p) (u p) = 0)
    (conv : Summable (advectTerm u v k)) :
    quadrature w (bilinear u v k) = modeSum k w u v := by
  change (inner ℂ w (bilinear u v k)).re = _
  rw [bilinear,pressure_pair k _ w perp]
  have inn := (innerSL ℂ w).map_tsum conv
  have hs := (innerSL ℂ w).summable conv
  simp only [innerSL_apply_apply] at inn hs
  rw [inn,Complex.re_tsum hs]
  apply tsum_congr
  intro p
  have sub : freq (k-p) = freq k - freq p := by ext j; fin_cases j <;> simp [freq]
  change (inner ℂ w ((-Complex.I * inner ℂ (freq (k-p)) (u p)) • v (k-p))).re = _
  simp [inner_smul_right,sub,inner_sub_left,div,work]

theorem discrepancy (k : Lattice) (w : CVec) (perp : inner ℂ w (freq k) = 0)
    {C : ℝ} (price : length k * ‖w‖ ≤ C) {u v : Field}
    (hu : admissible u) (hv : admissible v) (su : regular 5 u) (sv : regular 5 v) :
    |quadrature w (bilinear u u k) - quadrature w (bilinear v v k)| ≤
      C*(2*l2 v+l2 (u-v))*l2 (u-v) := by
  have conv {a : Field} (h : admissible a) (s : regular 5 a) := convolution_converges
    (lower_order h.1 (by decide : 0 ≤ 5) s) (lower_order h.1 (by decide : 1 ≤ 5) s) k
  rw [projected_work k w perp u u hu.2.2 (conv hu su),projected_work k w perp v v hv.2.2 (conv hv sv)]
  have a := lower_order hu.1 (by decide : 0 ≤ 5) su
  have b := lower_order hv.1 (by decide : 0 ≤ 5) sv
  apply mode_centered k w price
  · simpa only [regular,profile,pow_zero,one_mul,squareSummable] using a
  · simpa only [regular,profile,pow_zero,one_mul,squareSummable] using b
  · simpa only [regular,profile,pow_zero,one_mul,squareSummable] using SuccessorStrong.regular_sub a b

/-- Variation of constants tested by a continuous real quadrature on one mode.
The caller supplies a time in the domain of the existing viscosity-one IVP. -/
theorem duhamel_lower (v : State) (k : Lattice) (w : CVec) {start T : ℝ}
    (start0 : 0 ≤ start) (t0 : 0 ≤ T) (life : before (PeriodicIVP.flow.limit v) (start+T))
    (f : ℝ → ℝ) (integrable : IntervalIntegrable (fun r => Real.exp (-(T-r)*length k^2)*f r) volume 0 T)
    (lower : ∀ r ∈ Icc 0 T, f r ≤ quadrature w
      (bilinear (PeriodicIVP.flow.value v (start+r)).val (PeriodicIVP.flow.value v (start+r)).val k)) :
    (∫ r in (0:ℝ)..T, Real.exp (-(T-r)*length k^2)*f r) ≤
      quadrature w ((PeriodicIVP.flow.value v (start+T)).val k) -
        Real.exp (-T*length k^2)*quadrature w ((PeriodicIVP.flow.value v start).val k) := by
  let M := PeriodicIVP.flow
  let b (r : ℝ) := bilinear (M.value v (start+r)).val (M.value v (start+r)).val k
  let h (r : ℝ) := Real.exp (-(T-r)*length k^2)
  have cb : ContinuousOn b (Icc 0 T) := OpeningWeight.shifted_continuous start0
    (OpeningWeight.force_continuous M v k (add_nonneg start0 t0) life)
  have ch : Continuous h := by dsimp [h]; fun_prop
  have ci : IntervalIntegrable (fun r => h r • b r) volume 0 T :=
    (ch.continuousOn.smul cb).intervalIntegrable_of_Icc t0
  have eq := congrArg (quadrature w) (OpeningWeight.duhamel_from M v k start0 t0 life)
  simp only [map_add,map_smul,smul_eq_mul] at eq
  change _ = _ + quadrature w (∫ r in (0:ℝ)..T, h r • b r) at eq
  rw [←(quadrature w).intervalIntegral_comp_comm ci] at eq
  simp only [map_smul,smul_eq_mul] at eq
  have le : (∫ r in (0:ℝ)..T, h r*f r) ≤ ∫ r in (0:ℝ)..T, h r*quadrature w (b r) := by
    apply intervalIntegral.integral_mono_on t0 integrable
      ((ch.continuousOn.mul ((quadrature w).continuous.comp_continuousOn cb)).intervalIntegrable_of_Icc t0)
    intro r hr
    exact mul_le_mul_of_nonneg_left (lower r hr) (Real.exp_pos _).le
  linarith only [le,eq]

/-- An a posteriori signed bound for a transverse Fourier wave. Only the
discrepancy is priced absolutely. The interval comes from the existing solution. -/
theorem reference_lower (v : State) (k : Lattice) (w : CVec) (perp : inner ℂ w (freq k) = 0)
    {C start T : ℝ} (price : length k * ‖w‖ ≤ C) (start0 : 0 ≤ start) (t0 : 0 ≤ T)
    (life : before (PeriodicIVP.flow.limit v) (start+T)) (V : ℝ → Field) (B E : ℝ → ℝ)
    (valid : ∀ r ∈ Icc 0 T, admissible (V r) ∧ regular 5 (V r))
    (size : ∀ r ∈ Icc 0 T, l2 (V r) ≤ B r)
    (close : ∀ r ∈ Icc 0 T, l2 ((PeriodicIVP.flow.value v (start+r)).val-V r) ≤ E r)
    (integrable : IntervalIntegrable (fun r => Real.exp (-(T-r)*length k^2)*
      (quadrature w (bilinear (V r) (V r) k)-C*(2*B r+E r)*E r)) volume 0 T) :
    (∫ r in (0:ℝ)..T, Real.exp (-(T-r)*length k^2)*
        (quadrature w (bilinear (V r) (V r) k)-C*(2*B r+E r)*E r)) ≤
      quadrature w ((PeriodicIVP.flow.value v (start+T)).val k) -
        Real.exp (-T*length k^2)*quadrature w ((PeriodicIVP.flow.value v start).val k) := by
  apply duhamel_lower v k w start0 t0 life _ integrable
  intro r hr
  let u := PeriodicIVP.flow.value v (start+r)
  have h := discrepancy k w perp price u.property.1 (valid r hr).1 u.property.2 (valid r hr).2
  have C0 := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans price
  have sz := size r hr
  have err := close r hr
  change l2 (u.val-V r) ≤ E r at err
  have est : C*(2*l2 (V r)+l2 (u.val-V r))*l2 (u.val-V r) ≤ C*(2*B r+E r)*E r := by
    have b0 := (Real.sqrt_nonneg _).trans sz
    have e0 := (Real.sqrt_nonneg _).trans err
    gcongr
    all_goals exact Real.sqrt_nonneg _
  linarith only [(abs_le.mp (h.trans est)).1]

end
end Toromi.SignedObservable
