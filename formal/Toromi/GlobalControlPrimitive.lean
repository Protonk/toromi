import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith

namespace Toromi.GlobalControl
open Set Real MeasureTheory
noncomputable section

/-- A scalar integrated estimate gives a differentiable upper bound. Only the
source and dissipation are differentiated through their integrals. -/
theorem integrated_primitive {x F z : ℝ → ℝ} {T c : ℝ} (hT : 0 ≤ T)
    (hF : ContinuousOn F (Icc 0 T)) (hz : ContinuousOn z (Icc 0 T))
    (law : ∀ s ∈ Icc 0 T, x s + (∫ r in 0..s, z r) ≤ x 0 + ∫ r in 0..s, F r) :
    ∃ U : ℝ → ℝ, U 0 = x 0 ∧ Continuous U ∧
      (∀ s ∈ Ico 0 T, HasDerivWithinAt U (F s-(1-c)*z s) (Ici s) s) ∧
      ∀ s ∈ Icc 0 T, x s+c*(∫ r in 0..s, z r) ≤ U s := by
  let G (r : ℝ) := F r-(1-c)*z r
  let g := IccExtend hT (fun r : Icc 0 T => G r)
  have cg : Continuous g := (continuousOn_iff_continuous_domRestrict.mp (hF.sub (hz.const_mul (1-c)))).Icc_extend'
  have agree (r : ℝ) (hr : r ∈ Icc 0 T) : g r = G r := IccExtend_of_mem hT _ hr
  let U (s : ℝ) := x 0 + ∫ r in 0..s, g r
  have d (s : ℝ) : HasDerivAt U (g s) s := (intervalIntegral.integral_hasDerivAt_right
    (cg.intervalIntegrable 0 s) cg.stronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt).const_add _
  refine ⟨U,by simp [U],continuous_iff_continuousAt.mpr (fun r => (d r).continuousAt),
    fun s hs => ?_,fun s hs => ?_⟩
  · rw [←show g s = F s - (1-c)*z s from agree s ⟨hs.1,hs.2.le⟩]
    exact (d s).hasDerivWithinAt
  · have sub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc le_rfl hs.2
    have eq : (∫ r in 0..s, g r) = ∫ r in 0..s, G r := intervalIntegral.integral_congr (by
      rw [uIcc_of_le hs.1]; exact fun r hr => agree r (sub hr))
    have hh := (hF.mono sub).intervalIntegrable_of_Icc (μ := volume) hs.1
    have zz := ((hz.const_mul (1-c)).mono sub).intervalIntegrable_of_Icc (μ := volume) hs.1
    dsimp only [U]
    rw [eq,show (∫ r in 0..s, G r) = (∫ r in 0..s, F r)-(1-c)*(∫ r in 0..s, z r) by
      dsimp only [G]; rw [intervalIntegral.integral_sub hh zz,intervalIntegral.integral_const_mul]]
    linarith only [law s hs]

theorem positive_integral {z : ℝ → ℝ} {s T : ℝ} (hs : s ∈ Icc 0 T)
    (nn : ∀ t ∈ Icc 0 T, 0 ≤ z t) : 0 ≤ ∫ r in 0..s, z r :=
  intervalIntegral.integral_nonneg hs.1 (fun r hr => nn r ⟨hr.1,hr.2.trans hs.2⟩)

end
end Toromi.GlobalControl
