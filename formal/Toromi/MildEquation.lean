import Toromi.MildRestart
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Toromi.MildEquation
open Sobolev PeriodicStability LocalH3 MildState MildRestart TimeDuhamel Set Filter Real MeasureTheory
open scoped Topology
noncomputable section

def atTime {T : ℝ} (hT : 0 ≤ T) (u : Path State T) (t : ℝ) : State :=
  u (projIcc 0 T hT t)

theorem continuous_atTime {T : ℝ} (hT : 0 ≤ T) (u : Path State T) :
    Continuous (atTime hT u) := u.continuous.comp continuous_projIcc

def evaluation (k : Lattice) : State →L[ℝ] CVec :=
  (lp.evalCLM ℝ (fun _ : Lattice => CVec) 2 k).comp MildState.space.subtypeL

def force (k : Lattice) (u : State) : CVec := length k • evaluation k (product u u)

theorem force_mode (k : Lattice) (a : State) : force k a = weighted 3 (bilinear (raw a) (raw a)) k := by
  change length k • (length k ^ 2 • bilinear (raw a) (raw a) k) = length k ^ 3 • bilinear (raw a) (raw a) k
  rw [smul_smul]
  congr 1
  ring

theorem continuous_force (k : Lattice) : Continuous (force k) := by
  have diag : Continuous (fun x : State => (x,x)) := continuous_id.prodMk continuous_id
  have f := bounded_product.continuous.comp diag
  have g := (evaluation k).continuous.comp f
  exact (continuous_const (y := length k)).smul g

/-- Extract a mode after integrating at all Fourier keys. The heat multiplier
uses the physical lag, and its input is read from the same earlier path. -/
theorem extracted_integral {T : ℝ} (hT : 0 ≤ T) (u : Path State T) (k : Lattice) (t : Icc (0:ℝ) T) :
    evaluation k (integrate hT kernel u u t) =
      ∫ s in (0:ℝ)..(t:ℝ), Real.exp (-s*length k^2) • force k (atTime hT u ((t:ℝ)-s)) := by
  let q (s : ℝ) := Real.exp (-s*length k^2) • force k (atTime hT u ((t:ℝ)-s))
  change evaluation k (∫ z in (0:ℝ)..1, integrand hT kernel u u t z) = ∫ s in (0:ℝ)..(t:ℝ), q s
  rw [← (evaluation k).intervalIntegral_comp_comm (TimeDuhamel.integrable hT kernel u u t)]
  calc _ = ∫ z in (0:ℝ)..1, (t:ℝ) • q ((t:ℝ)*z) := by
             apply intervalIntegral.integral_congr_ae
             apply Eventually.of_forall
             intro z hz
             have zpos := (show z ∈ Ioc (0:ℝ) 1 by simpa only [uIoc_of_le zero_le_one] using hz).1
             by_cases zero : (t:ℝ)=0
             · simp [integrand,zero]
             · have lag := mul_pos (t.2.1.lt_of_ne' zero) zpos
               rw [integrand,map_smul]
               congr 1
               let X := atTime hT u ((t:ℝ)-(t:ℝ)*z)
               have arg : (t:ℝ)*(1-z)=(t:ℝ)-(t:ℝ)*z := by ring
               change (gainMap ((t:ℝ)*z) (product (u (projIcc _ _ hT ((t:ℝ)*(1-z))))
                 (u (projIcc _ _ hT ((t:ℝ)*(1-z))))).val) k = q ((t:ℝ)*z)
               rw [arg,gainMap_apply]
               change gainFactor ((t:ℝ)*z) k • (product X X).val k =
                 Real.exp (-((t:ℝ)*z)*length k^2) • (length k • (product X X).val k)
               rw [gainFactor,if_pos lag,heatFactor,max_eq_left lag.le,smul_smul,mul_comm (length k)]
       _ = _ := by rw [intervalIntegral.integral_smul,intervalIntegral.smul_integral_comp_mul_left]; simp

theorem variation {T : ℝ} (hT : 0 ≤ T) (a : State) (u : Path State T)
    (mild : u = free a T + integrate hT kernel u u) (k : Lattice) {t : ℝ} (ht : t ∈ Icc 0 T) :
    evaluation k (atTime hT u t) = Real.exp (-t*length k^2) •
      (evaluation k a + ∫ s in (0:ℝ)..t, Real.exp (s*length k^2) • force k (atTime hT u s)) := by
  let t' : Icc (0:ℝ) T := ⟨t,ht⟩
  have recurrence := congrArg (fun v : Path State T => evaluation k (v t')) mild
  simp only [ContinuousMap.add_apply,map_add,extracted_integral] at recurrence
  rw [atTime,projIcc_of_mem _ ht]
  change evaluation k (u t') = _
  rw [recurrence]
  have freeVal : evaluation k (free a T t') = Real.exp (-t*length k^2) • evaluation k a := by
    exact (free_mode a T t' k).trans (by simp only [heatFactor,max_eq_left ht.1,t']; rfl)
  rw [freeVal,smul_add]
  congr 1
  let f (s : ℝ) := Real.exp (s*length k^2) • force k (atTime hT u s)
  have split (s : ℝ) : Real.exp (-s*length k^2) • force k (atTime hT u (t-s)) =
      Real.exp (-t*length k^2) • f (t-s) := by
    dsimp only [f]
    rw [smul_smul,←Real.exp_add]
    congr 2
    ring
  change (∫ s in (0:ℝ)..t, Real.exp (-s*length k^2) • force k (atTime hT u (t-s))) =
    Real.exp (-t*length k^2) • ∫ s in (0:ℝ)..t, f s
  simp_rw [split]
  rw [intervalIntegral.integral_smul,intervalIntegral.integral_comp_sub_left]
  simp

/-- At every key the mild path obeys the unforced projected Fourier equation. -/
theorem differential {T : ℝ} (hT : 0 ≤ T) (a : State) (u : Path State T)
    (mild : u = free a T + integrate hT kernel u u) (k : Lattice) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => evaluation k (atTime hT u s))
      ((-(length k)^2 : ℝ) • evaluation k (atTime hT u t) + force k (atTime hT u t)) (Icc 0 T) t := by
  let rate := length k^2
  let f (s : ℝ) := Real.exp (s*rate) • force k (atTime hT u s)
  have cf : Continuous f := (Real.continuous_exp.comp (continuous_id.mul continuous_const)).smul
    ((continuous_force k).comp (continuous_atTime hT u))
  have prim := intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable 0 t)
    cf.stronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt
  let G (s : ℝ) := evaluation k a + ∫ z in (0:ℝ)..s, f z
  have derG : HasDerivAt G (f t) t := by
    apply prim.const_add
  have derH : HasDerivAt (fun s : ℝ => Real.exp (-s*rate)) (Real.exp (-t*rate)*(-rate)) t := by
    simpa using ((hasDerivAt_id t).neg.mul_const rate).exp
  have deriv := derH.smul derG
  have equal (s : ℝ) (hs : s ∈ Icc 0 T) : evaluation k (atTime hT u s) = Real.exp (-s*rate) • G s :=
    variation hT a u mild k hs
  have d : Real.exp (-t*rate) • f t + (Real.exp (-t*rate)*(-rate)) • G t =
        (-rate) • evaluation k (atTime hT u t) + force k (atTime hT u t) := by
    rw [equal _ ht]
    simp only [f,smul_smul,←Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero,one_smul]
    rw [mul_neg,mul_comm (Real.exp _)]
    abel
  rw [← d]
  exact deriv.hasDerivWithinAt.congr equal (equal _ ht)

end
end Toromi.MildEquation
