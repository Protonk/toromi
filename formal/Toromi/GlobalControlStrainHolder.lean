import Toromi.GlobalControlSpatialMean
import Toromi.StrainField

namespace Toromi.GlobalControl
open Real TorusSeries Finset Matrix
noncomputable section

/-- The pointwise square of the Frobenius norm of the symmetric gradient. -/
def strainDensity (A : StrainField.Tensor) := ∑ p : Fin 3 × Fin 3, ‖StrainField.sym A p.1 p.2‖^2

private def realStrain (A : StrainField.Tensor) : Tensor := fun i j => (StrainField.sym A i j).re

private theorem sym_real {A : StrainField.Tensor} (re : ∀ i j, (A i j).im=0) (i j : Fin 3) :
    ((realStrain A i j : ℝ):ℂ) = StrainField.sym A i j := by
  apply Complex.ext
  · rfl
  · simp [StrainField.sym,Complex.div_ofNat_im,re]

private theorem density_eq (A : StrainField.Tensor) (re : ∀ i j, (A i j).im=0) :
    strainDensity A = frobSq (realStrain A) := by
  unfold strainDensity frobSq
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [←sym_real re]
  simp

private theorem trace_eq (A : StrainField.Tensor) (re : ∀ i j, (A i j).im=0) :
    (((realStrain A*realStrain A*realStrain A).trace : ℝ):ℂ) =
      (StrainField.sym A*StrainField.sym A*StrainField.sym A).trace := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul,sym_real re]

private theorem pointwise (A : StrainField.Tensor) (tr : A.trace=0) (re : ∀ i j, (A i j).im=0) :
    6*((realStrain A*realStrain A*realStrain A).trace)^2 ≤ (strainDensity A)^3 := by
  have symmetric : (realStrain A).IsSymm := by
    ext i j
    change ((A j i+A i j)/2).re = ((A i j+A j i)/2).re
    rw [add_comm]
  have diagonal (j : Fin 3) : StrainField.sym A j j = A j j := by unfold StrainField.sym; ring
  have tracefree : (realStrain A).trace=0 := by
    have h := congrArg Complex.re tr
    simpa only [realStrain,Matrix.trace,Matrix.diag,diagonal,Complex.re_sum,Complex.zero_re] using h
  rw [density_eq _ re]
  exact trace_cube_sq symmetric tracefree

/-- The two normalized strain norms, periodic determinant cancellation and the
pointwise trace inequality give the sharp price on the nonlinear stretching.
No component of the squared strain is assumed to have mean zero. -/
theorem mean_stretch {A : Point → StrainField.Tensor} {X R Z : ℝ}
    (cont : ∀ i j, Continuous (fun x => A x i j)) (tr : ∀ x, (A x).trace=0)
    (re : ∀ x i j, (A x i j).im=0)
    (det : ObservablePairing.mean (fun x => (A x).det) = 0)
    (X0 : 0 ≤ X) (Z0 : 0 ≤ Z)
    (second : ObservablePairing.mean (fun x => (strainDensity (A x):ℂ)) = X^2/2)
    (fourth : ObservablePairing.mean (fun x => ((strainDensity (A x))^2 : ℝ)) ≤ Z*(R^2/2)^2) :
    |ObservablePairing.mean (fun x => StrainField.cubicGradient (A x))| ≤ sqrt (Z/27)*X*R^2 := by
  let C (x : Point) := (realStrain (A x)*realStrain (A x)*realStrain (A x)).trace
  let F (x : Point) := strainDensity (A x)
  have sc (i j : Fin 3) : Continuous (fun x => StrainField.sym (A x) i j) := ((cont i j).add (cont j i)).div_const 2
  have rc (i j : Fin 3) : Continuous (fun x => realStrain (A x) i j) := Complex.continuous_re.comp (sc i j)
  have cC : Continuous C := by
    dsimp only [C,Matrix.trace,Matrix.diag,Matrix.mul_apply]
    fun_prop (disch := exact rc _ _)
  have cF : Continuous F := continuous_finsetSum _ (fun i _ => (sc i.1 i.2).norm.pow 2)
  have nn (x : Point) : 0 ≤ F x := sum_nonneg (fun _ _ => sq_nonneg _)
  have k := mean_trace_holder F C cF cC nn (fun x => pointwise (A x) (tr x) (re x))
  change 6*(ObservablePairing.mean (fun x => (C x:ℂ)))^2 ≤
    ObservablePairing.mean (fun x => (strainDensity (A x):ℂ)) *
      ObservablePairing.mean (fun x => ((strainDensity (A x))^2 : ℝ)) at k
  rw [second] at k
  have bound := k.trans (mul_le_mul_of_nonneg_left fourth (show 0 ≤ X^2/2 by positivity))
  let B : C(Point,ℂ) := ⟨fun x => (C x:ℂ),Complex.continuous_ofReal.comp cC⟩
  let D : C(Point,ℂ) := ⟨fun x => (A x).det,by simp only [Matrix.det_fin_three]; fun_prop (disch := exact cont _ _)⟩
  have decomposition (x : Point) : StrainField.cubicGradient (A x) = ((4/3:ℝ):ℂ)*B x-D x := by
    rw [StrainField.cubic_decomposition (tr x)]
    change _ = ((4/3:ℝ):ℂ)*((C x : ℝ):ℂ)-(A x).det
    rw [show ((C x : ℝ):ℂ) = _ from trace_eq _ (re x)]
    push_cast; rfl
  have eq : ObservablePairing.mean (fun x => StrainField.cubicGradient (A x)) =
      (4/3)*ObservablePairing.mean B := by
    simp_rw [decomposition]
    let H : C(Point,ℂ) := (4/3:ℝ) • B-D
    change ObservablePairing.mean H = _
    rw [←meanMap_eq H,←meanMap_eq B]
    have d : meanMap D = 0 := (meanMap_eq D).trans det
    simp only [H,map_sub,map_smul,smul_eq_mul,d,sub_zero]
  rw [eq]
  have norm : 0 ≤ sqrt (Z/27)*X*R^2 := mul_nonneg (mul_nonneg (sqrt_nonneg _) X0) (sq_nonneg _)
  apply le_of_sq_le_sq _ norm
  simp only [sq_abs,mul_pow,Real.sq_sqrt (div_nonneg Z0 (by norm_num : (0:ℝ)≤27))]
  change 6*(ObservablePairing.mean B)^2 ≤ _ at bound
  nlinarith only [bound]

end
end Toromi.GlobalControl
