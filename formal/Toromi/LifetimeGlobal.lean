import Toromi.LifetimeTail
import Toromi.LifetimeEntry
import Toromi.LifetimeRestart

namespace Toromi.Lifetime
open GlobalControl PeriodicStability SuccessorProcedure FixedReceiver Set
noncomputable section

theorem observable_pos_iff_global (v : State) :
    0 < observable v ↔ PeriodicIVP.flow.limit v = none := by
  refine ⟨global_of_pos v,fun life => ?_⟩
  obtain ⟨b,hb,small⟩ := global_entry v life
  exact pos_of_small_entry v ⟨hb.1,by simp [before,life]⟩ small

theorem observable_zero_iff_breakdown (v : State) :
    observable v = 0 ↔ ∃ m, PeriodicIVP.flow.limit v = some m := by
  constructor
  · intro zero
    cases h : PeriodicIVP.flow.limit v with
    | none => exact False.elim ((observable_pos_iff_global v).mpr h |>.ne' <| zero)
    | some m => exact ⟨m,rfl⟩
  · rintro ⟨m,hm⟩
    exact zero_of_breakdown v hm

theorem finite_endpoint_bound (v : State) {m : ℝ} (hm : PeriodicIVP.flow.limit v = some m) :
    m ≤ 26 * (l2 v.val)^2 := by
  by_contra! gt
  obtain ⟨h,hlo,hhi⟩ := exists_between gt
  have hh : 0 ≤ h := (by positivity : 0 ≤ 26 * (l2 v.val)^2).trans hlo.le
  have live : before (PeriodicIVP.flow.limit v) h := by simp [before,hm,hhi]
  obtain ⟨b,hb,small⟩ := entry_on_prefix v (ε := 1) (by norm_num) hh live (by simpa using hlo)
  have pos := pos_of_small_entry v (b := b) ⟨hb.1,fun n hn => hb.2.trans_lt (live n hn)⟩ small
  rw [zero_of_breakdown v hm] at pos
  exact lt_irrefl _ pos

end
end Toromi.Lifetime
