import Toromi.LifetimeComparisonNative

namespace Toromi.Lifetime
open Set Sobolev GlobalControl SuccessorProcedure Filter MeasureTheory
noncomputable section

def pathWeight (A : ℝ → ℝ) (t : ℝ) := Real.exp (-(∫ s in 0..t, A s^2))

theorem pathWeight_zero (A : ℝ → ℝ) : pathWeight A 0 = 1 := by simp [pathWeight]

theorem pathWeight_pos (A : ℝ → ℝ) (t : ℝ) : 0 < pathWeight A t := Real.exp_pos _

theorem pathWeight_antitone {H : ℝ} {A : ℝ → ℝ} (c : ContinuousOn A (Icc 0 H)) :
    AntitoneOn (pathWeight A) (Icc 0 H) := by
  intro s hs t ht hst
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  apply intervalIntegral.integral_mono_interval le_rfl hs.1 hst (Eventually.of_forall (fun _ => sq_nonneg _))
  exact ((c.pow 2).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1

theorem pathWeight_regular {A : ℝ → ℝ} {H : ℝ} (hH : 0 ≤ H) (c : ContinuousOn A (Icc 0 H)) :
    ContinuousOn (pathWeight A) (Icc 0 H) ∧ ∀ t ∈ Ico 0 H,
      HasDerivWithinAt (pathWeight A) (-(A t)^2*pathWeight A t) (Ici t) t := by
  let g := IccExtend hH (fun s : Icc 0 H => A s ^ 2)
  have cg : Continuous g := (continuousOn_iff_continuous_domRestrict.mp (c.pow 2)).Icc_extend'
  let P (t : ℝ) := Real.exp (-(∫ s in 0..t, g s))
  have agree (t : ℝ) (ht : t ∈ Icc 0 H) : pathWeight A t = P t := by
    apply congrArg (fun z : ℝ => Real.exp (-z))
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact fun s hs => (IccExtend_of_mem hH (fun r : Icc 0 H => A r^2) ⟨hs.1,hs.2.trans ht.2⟩).symm
  have d (t : ℝ) : HasDerivAt P (-g t*P t) t := by
    rw [mul_comm]
    exact (intervalIntegral.integral_hasDerivAt_right
      (cg.intervalIntegrable 0 t) cg.stronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt).neg.exp
  refine ⟨(continuous_iff_continuousAt.mpr (fun t => (d t).continuousAt)).continuousOn.congr agree,?_⟩
  intro t ht
  have mem : t ∈ Icc 0 H := ⟨ht.1,ht.2.le⟩
  have hg : g t = A t^2 := IccExtend_of_mem hH _ mem
  rw [agree t mem,←hg]
  apply (d t).hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ (show t ∈ Ici t from Set.mem_Ici.mpr le_rfl)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)] with s
    (hs : t ≤ s) (hhh : s < H)
  exact agree s ⟨ht.1.trans hs,hhh.le⟩

theorem wiener_gap (u v : State) : |wiener u.val - wiener v.val| ≤ wiener (u.val-v.val) := by
  rw [abs_le]
  have h := full_triangle u v
  have h' := full_triangle v u
  have e : wiener (v.val-u.val) = wiener (u.val-v.val) := by
    apply tsum_congr
    exact fun k => norm_sub_rev _ _
  rw [e] at h'
  constructor <;> linarith

end
end Toromi.Lifetime
