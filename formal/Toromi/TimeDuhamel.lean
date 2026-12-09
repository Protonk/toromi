import Toromi.LocalH3
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc

namespace Toromi.TimeDuhamel
open Real Set MeasureTheory Filter
open scoped Topology
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
abbrev Path (X : Type*) [TopologicalSpace X] (T : ℝ) := C(Icc (0:ℝ) T, X)

/-- A smoothed spatial product. The singularity at lag zero is integrable in
physical time. Continuity is joint in positive lag and both input fields. -/
structure Kernel (X : Type*) [NormedAddCommGroup X] where
  eval : ℝ → X → X → X
  continuous_pos : ∀ s > 0, ∀ a b,
    ContinuousAt (fun x : ℝ × X × X => eval x.1 x.2.1 x.2.2) (s,a,b)
  bound : ∀ s > 0, ∀ a b, ‖eval s a b‖ ≤ (32 / sqrt s) * ‖a‖ * ‖b‖
  difference : ∀ s > 0, ∀ u v, eval s u u - eval s v v = eval s (u-v) u + eval s v (u-v)

private def past {T : ℝ} (hT : 0 ≤ T) (t : Icc (0:ℝ) T) (z : ℝ) :=
  projIcc 0 T hT ((t:ℝ)*(1-z))

/-- z is the fraction of elapsed time spent in the heat kernel, so the physical lag
is tz and the forcing-free nonlinear input is read at t(1-z). -/
def integrand {T : ℝ} (hT : 0 ≤ T) (K : Kernel X) (u v : Path X T)
    (t : Icc (0:ℝ) T) (z : ℝ) :=
  (t:ℝ) • K.eval ((t:ℝ)*z) (u (past hT t z)) (v (past hT t z))

private def power (z : ℝ) := z ^ (-(1/2) : ℝ)

private theorem power_eq {z : ℝ} (hz : 0 < z) : power z = 1 / sqrt z := by
  rw [power,Real.rpow_neg hz.le,← Real.sqrt_eq_rpow,one_div]

private theorem power_integrable : IntervalIntegrable power volume 0 1 :=
  intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < (-(1/2):ℝ))

private theorem power_integral : ∫ z in (0:ℝ)..1, power z = 2 := by
  rw [show power = (fun z : ℝ => z ^ (-(1/2) : ℝ)) from rfl, integral_rpow (Or.inl (by norm_num))]
  norm_num

private theorem bound {T : ℝ} (hT : 0 ≤ T) (K : Kernel X) (u v : Path X T)
    (t : Icc (0:ℝ) T) {z : ℝ} (hz : 0 < z) :
    ‖integrand hT K u v t z‖ ≤ (32 * sqrt (t:ℝ) * ‖u‖ * ‖v‖) * power z := by
  have tn : 0 ≤ (t:ℝ) := t.2.1
  by_cases zero : (t:ℝ) = 0
  · simp [integrand, zero]
  · have tp : 0 < (t:ℝ) := tn.lt_of_ne' zero
    have point := K.bound _ (mul_pos tp hz) (u (past hT t z)) (v (past hT t z))
    have mult : 0 ≤ 32 / sqrt ((t:ℝ)*z) := by positivity
    rw [integrand,norm_smul,Real.norm_eq_abs,abs_of_nonneg tn]
    calc _ ≤ (t:ℝ) * ((32/sqrt ((t:ℝ)*z)) * ‖u‖ * ‖v‖) := by
              apply mul_le_mul_of_nonneg_left (point.trans _) tn
              gcongr
              · exact u.norm_coe_le_norm _
              · exact v.norm_coe_le_norm _
         _ = _ := by
              rw [Real.sqrt_mul tn,power_eq hz]
              field_simp [(Real.sqrt_pos.mpr tp).ne',(Real.sqrt_pos.mpr hz).ne']
              rw [Real.sq_sqrt tn]

private theorem continuous_lag {T : ℝ} (hT : 0 ≤ T) (K : Kernel X) (u v : Path X T)
    (t : Icc (0:ℝ) T) : ContinuousOn (integrand hT K u v t) (Ioc 0 1) := by
  by_cases zero : (t:ℝ) = 0
  · have eq : integrand hT K u v t = fun _ => 0 := by funext z; simp [integrand,zero]
    rw [eq]
    exact continuousOn_const
  intro z hz
  have hp : Continuous fun s : ℝ => past hT t s :=
    continuous_projIcc.comp (continuous_const.mul (continuous_const.sub continuous_id))
  let g (s : ℝ) := ((t:ℝ)*s,u (past hT t s),v (past hT t s))
  have cg : Continuous g := (continuous_const.mul continuous_id).prodMk
    ((u.continuous.comp hp).prodMk (v.continuous.comp hp))
  have atg : ContinuousAt (fun x : ℝ × X × X => K.eval x.1 x.2.1 x.2.2) (g z) :=
    K.continuous_pos _ (mul_pos (t.2.1.lt_of_ne' zero) hz.1) _ _
  exact (continuousAt_const.smul (atg.comp (f := g) cg.continuousAt)).continuousWithinAt

private theorem continuous_time {T : ℝ} (hT : 0 ≤ T) (K : Kernel X) (u v : Path X T)
    (t : Icc (0:ℝ) T) {z : ℝ} (hz : 0 < z) :
    ContinuousAt (fun y => integrand hT K u v y z) t := by
  have hp : Continuous fun s : Icc (0:ℝ) T => past hT s z :=
    continuous_projIcc.comp (continuous_subtype_val.mul continuous_const)
  by_cases zero : (t:ℝ)=0
  · change Tendsto _ _ (𝓝 (integrand hT K u v t z))
    have lim : Tendsto (fun y : Icc (0:ℝ) T => (32*sqrt (y:ℝ)*‖u‖*‖v‖)*power z) (𝓝 t) (𝓝 0) := by
      have hc : Continuous fun y : Icc (0:ℝ) T => (32*sqrt (y:ℝ)*‖u‖*‖v‖)*power z := by fun_prop
      have tc := hc.continuousAt (x := t)
      change Tendsto _ _ (𝓝 ((32*sqrt (t:ℝ)*‖u‖*‖v‖)*power z)) at tc
      simpa [zero] using tc
    rw [show integrand hT K u v t z = 0 by simp [integrand,zero]]
    exact squeeze_zero_norm (fun y => bound hT K u v y hz) lim
  · let g (s : Icc (0:ℝ) T) := ((s:ℝ)*z,u (past hT s z),v (past hT s z))
    have cg : Continuous g := (continuous_subtype_val.mul continuous_const).prodMk
      ((u.continuous.comp hp).prodMk (v.continuous.comp hp))
    have atg : ContinuousAt (fun x : ℝ × X × X => K.eval x.1 x.2.1 x.2.2) (g t) :=
      K.continuous_pos _ (mul_pos (t.2.1.lt_of_ne' zero) hz) _ _
    exact continuous_subtype_val.continuousAt.smul (atg.comp (f := g) cg.continuousAt)

private theorem uniform_bound {T : ℝ} (hT : 0 ≤ T) (K : Kernel X) (u v : Path X T)
    (t : Icc (0:ℝ) T) {z : ℝ} (hz : 0 < z) :
    ‖integrand hT K u v t z‖ ≤ (32*sqrt T*‖u‖*‖v‖)*power z := by
  apply (bound hT K u v t hz).trans
  rw [power_eq hz]
  gcongr
  exact t.2.2

/-- The actual Bochner integral on continuous paths. Integrability at lag zero and
continuity in physical time are proved from the spatial estimate alone. -/
def integrate {T : ℝ} (hT : 0 ≤ T) (K : Kernel X) (u v : Path X T) : Path X T where
  toFun t := ∫ z in (0:ℝ)..1, integrand hT K u v t z
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply intervalIntegral.continuousAt_of_dominated_interval (bound := fun z => (32*sqrt T*‖u‖*‖v‖)*power z)
    · exact .of_forall (fun y => by simpa only [uIoc_of_le zero_le_one] using
        (continuous_lag hT K u v y).aestronglyMeasurable measurableSet_Ioc)
    · exact .of_forall fun y => .of_forall fun z hz => uniform_bound hT K u v y ((show z ∈ Ioc (0:ℝ) 1 by simpa only [uIoc_of_le zero_le_one] using hz).1)
    · exact power_integrable.const_mul _
    · exact .of_forall fun z hz => continuous_time hT K u v t ((show z ∈ Ioc (0:ℝ) 1 by simpa only [uIoc_of_le zero_le_one] using hz).1)

theorem integrate_estimate {T : ℝ} (hT : 0 ≤ T) (K : Kernel X) (u v : Path X T) :
    ‖integrate hT K u v‖ ≤ 64*sqrt T*‖u‖*‖v‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖∫ z in (0:ℝ)..1, integrand hT K u v t z‖ ≤ _
  have price := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (g := fun z => (32*sqrt T*‖u‖*‖v‖)*power z)
    (.of_forall fun z hz => uniform_bound hT K u v t hz.1)
    (power_integrable.const_mul _)
  rw [intervalIntegral.integral_const_mul,power_integral] at price
  linarith

theorem integrable {T : ℝ} (hT : 0 ≤ T) (K : Kernel X) (u v : Path X T) (t : Icc (0:ℝ) T) :
    IntervalIntegrable (integrand hT K u v t) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (power_integrable.const_mul (32*sqrt T*‖u‖*‖v‖))).mono'
    ((continuous_lag hT K u v t).aestronglyMeasurable measurableSet_Ioc)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := 1))]
    with z hz using uniform_bound hT K u v t hz.1

theorem integrate_difference {T : ℝ} (hT : 0 ≤ T) (K : Kernel X) (u v : Path X T) :
    integrate hT K u u - integrate hT K v v =
      integrate hT K (u-v) u + integrate hT K v (u-v) := by
  ext t
  change (∫ z in (0:ℝ)..1, integrand hT K u u t z) - (∫ z in (0:ℝ)..1, integrand hT K v v t z) =
    (∫ z in (0:ℝ)..1, integrand hT K (u-v) u t z) + (∫ z in (0:ℝ)..1, integrand hT K v (u-v) t z)
  rw [← intervalIntegral.integral_sub (integrable hT K u u t) (integrable hT K v v t),
    ← intervalIntegral.integral_add (integrable hT K (u-v) u t) (integrable hT K v (u-v) t)]
  apply intervalIntegral.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z hz
  have zpos : 0 < z := (show z ∈ Ioc (0:ℝ) 1 by simpa only [uIoc_of_le zero_le_one] using hz).1
  by_cases zero : (t:ℝ)=0
  · simp [integrand,zero]
  · simp only [integrand,ContinuousMap.sub_apply,← smul_sub,← smul_add,
      K.difference _ (mul_pos (t.2.1.lt_of_ne' zero) zpos)]

/-- Ordinary Duhamel integration in the physical lag variable, from zero to the
actual elapsed time. The parameterized integral above provides its continuity at zero. -/
theorem physical_lag {T : ℝ} (hT : 0 ≤ T) (K : Kernel X) (u v : Path X T) (t : Icc (0:ℝ) T) :
    integrate hT K u v t = ∫ s in (0:ℝ)..(t:ℝ), K.eval s
      (u (projIcc 0 T hT ((t:ℝ)-s))) (v (projIcc 0 T hT ((t:ℝ)-s))) := by
  let f (s : ℝ) := K.eval s (u (projIcc 0 T hT ((t:ℝ)-s))) (v (projIcc 0 T hT ((t:ℝ)-s)))
  have lag (z : ℝ) : integrand hT K u v t z = (t:ℝ) • f ((t:ℝ)*z) := by
    simp only [integrand,past,f,mul_sub,mul_one]
  change (∫ z in (0:ℝ)..1, integrand hT K u v t z) = ∫ s in (0:ℝ)..(t:ℝ), f s
  simp_rw [lag]
  rw [intervalIntegral.integral_smul,intervalIntegral.smul_integral_comp_mul_left]
  simp

theorem local_fixed_point [CompleteSpace X] {B : ℝ} (hB : 0 ≤ B) (K : Kernel X)
    (free : Path X (LocalH3.time B)) (datum : ‖free‖ ≤ B) :
    ∃! u : Path X (LocalH3.time B), ‖u‖ ≤ 2*(1+B) ∧ u = free + integrate (LocalH3.time_pos hB).le K u u :=
  LocalH3.picard hB free datum _ (integrate_estimate _ K) (integrate_difference _ K)

end
end Toromi.TimeDuhamel
