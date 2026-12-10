import Toromi.ObservablePairing
import Mathlib.Algebra.QuadraticDiscriminant

namespace Toromi.GlobalControl
open TorusSeries TorusExtraction Real
noncomputable section

private def lineMean : C(ℝ,ℂ) →ₗ[ℝ] ℂ where
  toFun f := Interpretation.mean1 f
  map_add' f g := by
    simp only [Interpretation.mean1,ContinuousMap.coe_add,Pi.add_apply,
      intervalIntegral.integral_add (f.continuous.intervalIntegrable ..) (g.continuous.intervalIntegrable ..),add_div]
  map_smul' c f := by
    simp only [Interpretation.mean1,ContinuousMap.coe_smul,Pi.smul_apply,Complex.real_smul,
      intervalIntegral.integral_const_mul,RingHom.id_apply]
    ring

private def slice {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] (f : C(X × ℝ,ℂ)) (x : X) : C(ℝ,ℂ) :=
  ⟨fun t => f (x,t),f.continuous.comp (continuous_const.prodMk continuous_id)⟩

private def axisMean {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] : C(X × ℝ,ℂ) →ₗ[ℝ] C(X,ℂ) where
  toFun f := ⟨fun x => lineMean (slice f x),by
    change Continuous (fun x => (∫ t in (0:ℝ)..2*π, f (x,t))/(2*(π:ℂ)))
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x t => f (x,t)) f.continuous _ _).div_const _⟩
  map_add' f g := by ext x; exact lineMean.map_add (slice f x) (slice g x)
  map_smul' c f := by ext x; exact lineMean.map_smul c (slice f x)

private def box : C(Point,ℂ) →ₗ[ℝ] C((ℝ × ℝ) × ℝ,ℂ) where
  toFun f := ⟨fun p => f (point p.1.1 p.1.2 p.2),f.continuous.comp (by
    apply continuous_pi; intro i; fin_cases i <;> simp [point] <;> fun_prop)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The real part of the normalized spatial mean is a positive real-linear
functional on continuous complex-valued functions on the periodic cover. -/
def meanMap : C(Point,ℂ) →ₗ[ℝ] ℝ :=
  Complex.reCLM.toLinearMap.comp (lineMean.comp (axisMean.comp (axisMean.comp box)))

theorem meanMap_eq (f : C(Point,ℂ)) : meanMap f = ObservablePairing.mean f := by
  simp only [ObservablePairing.mean,Interpretation.fourierCoeff,EndpointConversion.wave,Interpretation.angle]
  change (Interpretation.mean1 (fun x => Interpretation.mean1 (fun y => Interpretation.mean1
    (fun z => f (point x y z))))).re = _
  simp

private theorem line_pos (f : C(ℝ,ℂ)) (h : ∀ x, 0 ≤ (f x).re) : 0 ≤ (lineMean f).re := by
  have proj := (Complex.reCLM.intervalIntegral_comp_comm (f.continuous.intervalIntegrable
    (μ := MeasureTheory.volume) (0:ℝ) (2*π))).symm
  change (∫ x in (0:ℝ)..2*π, f x).re = ∫ x in (0:ℝ)..2*π, (f x).re at proj
  change 0 ≤ ((∫ x in (0:ℝ)..2*π, f x)/(2*(π:ℂ))).re
  rw [show 2*(π:ℂ) = ((2*π:ℝ):ℂ) by push_cast; rfl,Complex.div_ofReal_re,proj]
  exact div_nonneg (intervalIntegral.integral_nonneg (by positivity) (fun x _ => h x)) (by positivity)

theorem meanMap_nonneg (f : C(Point,ℂ)) (h : ∀ x, 0 ≤ (f x).re) : 0 ≤ meanMap f :=
  line_pos _ (fun x => line_pos _ (fun y => line_pos _ (fun z => h (point x y z))))

private theorem quadratic_price {F C : ℝ} (nn : 0 ≤ F) (pointwise : 6*C^2 ≤ F^3) (t : ℝ) :
    0 ≤ F^2*(t*t)+2*C*t+F/6 := by
  rcases nn.eq_or_lt with z | pos
  · rw [←z] at pointwise ⊢
    have h : C = 0 := by nlinarith only [pointwise,sq_nonneg C]
    rw [h]; norm_num
  · apply nonneg_of_mul_nonneg_right (a := F^2) _ (sq_pos_of_pos pos)
    nlinarith only [sq_nonneg (F^2*t+C),pointwise]

/-- Integrated Cauchy–Schwarz for the sharp trace-free strain inequality.
Apply positivity to the quadratic and use its discriminant, never dividing
by a spatial value or by an averaged norm at zero. -/
theorem mean_trace_holder (F C : Point → ℝ) (hF : Continuous F) (hC : Continuous C)
    (nonnegative : ∀ x, 0 ≤ F x) (sharp : ∀ x, 6*(C x)^2 ≤ (F x)^3) :
    6*(ObservablePairing.mean (fun x => (C x:ℂ)))^2 ≤
      ObservablePairing.mean (fun x => (F x:ℂ))*ObservablePairing.mean (fun x => ((F x)^2 : ℝ)) := by
  let A : C(Point,ℂ) := ⟨fun x => ((F x)^2 : ℝ), Complex.continuous_ofReal.comp (hF.pow 2)⟩
  let B : C(Point,ℂ) := ⟨fun x => (C x:ℂ), Complex.continuous_ofReal.comp hC⟩
  let D : C(Point,ℂ) := ⟨fun x => (F x:ℂ), Complex.continuous_ofReal.comp hF⟩
  have all (t : ℝ) : 0 ≤ meanMap A*(t*t)+ (2*meanMap B)*t + meanMap D/6 := by
    let U : C(Point,ℂ) := (t*t) • A+(2*t) • B + (1/6:ℝ) • D
    have p := meanMap_nonneg U (fun x => by
      change 0 ≤ (((t*t:ℝ):ℂ)*((F x)^2:ℝ) + ((2*t:ℝ):ℂ)*(C x:ℂ) + ((1/6:ℝ):ℂ)*(F x:ℂ)).re
      simp only [Complex.add_re,←Complex.ofReal_mul,Complex.ofReal_re]
      linarith only [quadratic_price (nonnegative x) (sharp x) t])
    simp only [U,map_add,map_smul,smul_eq_mul] at p
    linarith only [p]
  have dd := discrim_le_zero all
  unfold discrim at dd
  change 6*(ObservablePairing.mean B)^2 ≤ ObservablePairing.mean D*ObservablePairing.mean A
  simp only [←meanMap_eq]
  nlinarith only [dd]

end
end Toromi.GlobalControl
