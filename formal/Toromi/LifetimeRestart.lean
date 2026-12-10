import Toromi.LifetimeFlow

namespace Toromi.Lifetime
open GlobalControl Sobolev PeriodicStability SuccessorProcedure Set MeasureTheory
noncomputable section

/-- The translated maximal domains agree. If just one history ended earlier, its
H³ continuation alternative would contradict the compact bound on the other. -/
theorem restart_domain (v : State) {b s : ℝ} (hb : 0 ≤ b) (hbl : before (PeriodicIVP.flow.limit v) b)
    (hs : 0 ≤ s) : before (PeriodicIVP.flow.limit (PeriodicIVP.flow.value v b)) s ↔
    before (PeriodicIVP.flow.limit v) (b+s) := by
  let M := PeriodicIVP.flow
  let w := M.value v b
  have agree {r : ℝ} (hr : 0 ≤ r) (old : before (M.limit v) (b+r)) (fresh : before (M.limit w) r) :
      M.value w r = M.value v (b+r) := MaximalFourier.restart_agrees _ v hb hr old fresh
  constructor
  · intro fresh m hm
    by_contra! short
    change M.limit v = some m at hm
    have mb := hbl m hm
    have c := M.continuous3 w s hs fresh
    obtain ⟨K,hK⟩ := isCompact_Icc.bddAbove_image c.norm
    obtain ⟨r,hr,large⟩ := M.alternative v m hm b hb mb K
    have mem : r-b ∈ Icc 0 s := ⟨sub_nonneg.mpr hr.1, by linarith [hr.2]⟩
    have bound := hK (mem_image_of_mem _ mem)
    have old : before (M.limit v) (b+(r-b)) := by simp [before,hm,hr.2]
    have e := agree mem.1 old (fun n hn => mem.2.trans_lt (fresh n hn))
    change ‖hilbert3 (M.value w (r-b))‖ ≤ K at bound
    rw [e,add_sub_cancel] at bound
    linarith
  · intro old m hm
    by_contra! short
    change M.limit w = some m at hm
    have pos := M.positive w m hm
    have c := M.continuous3 v (b+s) (add_nonneg hb hs) old
    obtain ⟨K,hK⟩ := isCompact_Icc.bddAbove_image c.norm
    obtain ⟨r,hr,large⟩ := M.alternative w m hm 0 le_rfl pos K
    have mem : b+r ∈ Icc 0 (b+s) := ⟨add_nonneg hb hr.1,by linarith [hr.2]⟩
    have bound := hK (mem_image_of_mem _ mem)
    have fresh : before (M.limit w) r := by simp [before,hm,hr.2]
    have e := agree hr.1 (fun n hn => mem.2.trans_lt (old n hn)) fresh
    change ‖hilbert3 (M.value v (b+r))‖ ≤ K at bound
    rw [←e] at bound
    linarith

theorem observable_restart (v : State) {b : ℝ} (hb : b ∈ (flowPrefix v).attained) :
    observable v = Real.exp (-flowAction v b) * observable (PeriodicIVP.flow.value v b) := by
  let w := PeriodicIVP.flow.value v b
  apply restart (flowPrefix v) (flowPrefix w) hb
  · intro s hs
    exact ⟨fun h => ⟨add_nonneg hb.1 hs,(restart_domain v hb.1 hb.2 hs).mp h.2⟩,
      fun h => ⟨hs,(restart_domain v hb.1 hb.2 hs).mpr h.2⟩⟩
  · intro s hs
    have old := (restart_domain v hb.1 hb.2 hs.1).mp hs.2
    change flowAction v (b+s) = flowAction v b + flowAction w s
    rw [action_split v hb.1 (by linarith [hs.1]) old]
    congr 1
    change _ = ∫ r in 0..s, flowDensity w r
    rw [← show (∫ r in 0..s, flowDensity v (b+r)) = ∫ r in b..b+s, flowDensity v r by
      rw [intervalIntegral.integral_comp_add_left,add_zero]]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs.1]
    intro r hr
    have eq := MaximalFourier.restart_agrees MildStrongTime.uniform_local v hb.1 hr.1
      (fun n hn => (add_le_add (le_refl b) hr.2).trans_lt (old n hn)) (fun n hn => hr.2.trans_lt (hs.2 n hn))
    change PeriodicIVP.flow.value w r = PeriodicIVP.flow.value v (b+r) at eq
    simp only [flowDensity,eq]

end
end Toromi.Lifetime
