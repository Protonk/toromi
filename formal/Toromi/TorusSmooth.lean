import Toromi.TorusSeries
import Toromi.OpeningWeightBase

namespace Toromi.TorusSmooth
open TorusSeries Sobolev PeriodicStability Complex
noncomputable section

private def angleMap (k : Lattice) : Point →L[ℝ] ℝ :=
  ∑ j, (vector k j) • ContinuousLinearMap.proj j

private theorem angle_apply (k : Lattice) (x : Point) : angleMap k x = angle k x := by
  simp [angleMap,angle]

private theorem angle_norm (k : Lattice) : ‖angleMap k‖ ≤ 3*length k := by
  have nn : 0 ≤ length k := norm_nonneg _
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [angle_apply,angle]
  calc _ ≤ ∑ j, ‖vector k j*x j‖ := norm_sum_le _ _
       _ ≤ ∑ _j : Fin 3, length k*‖x‖ := by
         apply Finset.sum_le_sum
         intro j _
         rw [norm_mul]
         exact mul_le_mul (PiLp.norm_apply_le (vector k) j) (norm_le_pi_norm x j) (norm_nonneg _) nn
       _ = _ := by simp; ring

private def tone (c : ℂ) (s : ℝ) := Complex.exp (I*(s:ℂ))*c

private theorem smooth_tone (c : ℂ) {n : WithTop ℕ∞} : ContDiff ℝ n (tone c) :=
  (((contDiff_const.mul ofRealCLM.contDiff).cexp).mul contDiff_const)

private theorem tone_derivative (c : ℂ) (s : ℝ) : HasDerivAt (tone c) (tone (I*c) s) s := by
  have linear := ((hasDerivAt_id (s:ℂ)).const_mul I).cexp.mul_const c
  change HasDerivAt (fun t : ℝ => Complex.exp (I*(t:ℂ))*c) _ _
  simpa [tone,mul_assoc] using linear.comp_ofReal (z := s)

private theorem tone_power (n : ℕ) (c : ℂ) : iteratedDeriv n (tone c) = tone (I^n*c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext s
    rw [(tone_derivative _ _).deriv,pow_succ']
    simp [mul_assoc]

private theorem mode_bound (n : ℕ) (k : Lattice) (c : ℂ) (x : Point) :
    ‖iteratedFDeriv ℝ n (tone c ∘ angleMap k) x‖ ≤ (3*length k)^n*‖c‖ := by
  rw [(angleMap k).iteratedFDeriv_comp_right (smooth_tone (n := n) c) x le_rfl]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,tone_power]
  simp only [tone,norm_mul,norm_exp_I_mul_ofReal,norm_pow,norm_I,one_pow,one_mul,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (angle_norm k) n) (norm_nonneg _)

/-- Absolute Fourier moments of all orders give spatially smooth synthesis. -/
theorem velocity_of_moments {a : Coeffs} (moments : ∀ n : ℕ, Summable (profile n a))
    (j : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (TorusSeries.velocity a j) := by
  let f (k : Lattice) := tone (a k j) ∘ angleMap k
  have bound (n : ℕ) (k : Lattice) (x : Point) :
      ‖iteratedFDeriv ℝ n (f k) x‖ ≤ (3:ℝ)^n*profile n a k := by
    apply (mode_bound n k (a k j) x).trans
    rw [profile,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (a k) j)
      (pow_nonneg (norm_nonneg _) _)) (by positivity)
  have h := contDiff_tsum (𝕜 := ℝ) (N := (⊤ : ℕ∞)) (f := f) (v := fun n k => (3:ℝ)^n*profile n a k)
    (fun k => (smooth_tone _).comp (angleMap k).contDiff)
    (fun n _ => (moments n).mul_left _) (fun n k x _ => bound n k x)
  change ContDiff ℝ (⊤ : ℕ∞) (fun x => ∑' k, character k x * a k j)
  simpa only [f,Function.comp_apply,tone,angle_apply,character] using h

/-- Absolute exponential Fourier summability of the field at one physical time gives
spatial smoothness of its actual periodic synthesis in fixed Cartesian coordinates. -/
theorem velocity {a : Coeffs} (mean : a 0 = 0) (weighted : Summable (EndpointConversion.weighted a))
    (j : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (TorusSeries.velocity a j) :=
  velocity_of_moments (fun n =>
    (OpeningWeight.sobolev_fourier n a mean (EndpointConversion.all_orders a weighted (n+2))).1) j

end
end Toromi.TorusSmooth
