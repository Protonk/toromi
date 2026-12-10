import Toromi.LifetimeCore
import Toromi.GlobalControlGlobal

namespace Toromi.Lifetime
open GlobalControl Sobolev PeriodicStability SuccessorProcedure Set MeasureTheory
noncomputable section

def flowDensity (v : State) (t : ℝ) := wiener (PeriodicIVP.flow.value v t).val ^ 2

def flowAction (v : State) (t : ℝ) := ∫ s in 0..t, flowDensity v s

theorem density_cont (v : State) {t : ℝ} (ht : 0 ≤ t) (live : before (PeriodicIVP.flow.limit v) t) :
    ContinuousOn (flowDensity v) (Icc 0 t) := by
  have h := (self_masses v (b := 0) le_rfl ht (by simpa using live)).2.1
  simp only [zero_add] at h
  exact h.pow 2

theorem action_split (v : State) {b t : ℝ} (hb : 0 ≤ b) (hb' : b ≤ t)
    (live : before (PeriodicIVP.flow.limit v) t) :
    flowAction v t = flowAction v b + ∫ s in b..t, flowDensity v s := by
  have c := density_cont v (hb.trans hb') live
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((c.mono (Icc_subset_Icc_right hb')).intervalIntegrable_of_Icc hb)
    ((c.mono (Icc_subset_Icc_left hb)).intervalIntegrable_of_Icc hb')).symm

def flowPrefix (v : State) : PrefixAction where
  attained := {t | 0 ≤ t ∧ before (PeriodicIVP.flow.limit v) t}
  action := flowAction v
  zero_mem := ⟨le_rfl, PeriodicIVP.flow.positive v⟩
  time_nonneg := fun _ ht => ht.1
  action_zero := by simp [flowAction]
  mono := by
    intro a ha b hb hab
    rw [action_split v ha.1 hab hb.2]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _))

def observable (v : State) := G (flowPrefix v)

theorem global_of_pos (v : State) (h : 0 < observable v) : PeriodicIVP.flow.limit v = none := by
  obtain ⟨B,hB⟩ := (G_pos_iff_bounded _).mp h
  exact global_of_wiener v (B := B) (fun t ht live => hB t ⟨ht,live⟩)

theorem expensive_prefix (v : State) {m : ℝ} (hm : PeriodicIVP.flow.limit v = some m) (C : ℝ) :
    ∃ t, 0 ≤ t ∧ t < m ∧ C < flowAction v t := by
  by_contra! h
  have g := global_of_wiener v (B := C) (fun t ht live => h t ht (live m hm))
  rw [hm] at g
  contradiction

theorem zero_of_breakdown (v : State) {m : ℝ} (hm : PeriodicIVP.flow.limit v = some m) :
    observable v = 0 := by
  apply le_antisymm _ (G_nonneg _)
  by_contra! h
  have g := global_of_pos v h
  rw [hm] at g
  contradiction

/-- At a finite endpoint every sufficiently late attained prefix exceeds any
prescribed action, with no evaluations of the history at the endpoint. -/
theorem eventually_expensive (v : State) {m : ℝ} (hm : PeriodicIVP.flow.limit v = some m) (C : ℝ) :
    ∃ b ∈ Ico 0 m, ∀ t ∈ Ico b m, C < flowAction v t := by
  obtain ⟨b,hb,bm,high⟩ := expensive_prefix v hm C
  refine ⟨b,⟨hb,bm⟩,fun t ht => high.trans_le ?_⟩
  apply (flowPrefix v).mono _ _ ht.1
  · exact ⟨hb,by simp [before,hm,bm]⟩
  · exact ⟨hb.trans ht.1,by simp [before,hm,ht.2]⟩

theorem weights_vanish_at_breakdown (v : State) {m : ℝ} (hm : PeriodicIVP.flow.limit v = some m)
    {ε : ℝ} (hε : 0 < ε) : ∃ b ∈ Ico 0 m, ∀ t ∈ Ico b m, Real.exp (-flowAction v t) < ε := by
  obtain ⟨b,hb,h⟩ := eventually_expensive v hm (-Real.log ε)
  exact ⟨b,hb,fun t ht => (Real.exp_lt_exp.mpr (by linarith [h t ht])).trans_eq (Real.exp_log hε)⟩

end
end Toromi.Lifetime
