import Toromi.LifetimeComparisonEnclosure
import Toromi.LifetimeGlobal

namespace Toromi.Lifetime
open Set Sobolev GlobalControl PeriodicStability SuccessorProcedure FixedReceiver
noncomputable section

theorem rational_small_global (a : State) (life : PeriodicIVP.flow.limit a = none)
    {ε : ℝ} (he : 0 < ε) :
    ∃ h : ℚ, 0 < h ∧ minusOne (PeriodicIVP.flow.value a h).val < ε := by
  let T := 1+26*(l2 a.val)^2/ε^2
  have hn : 0 ≤ T := by dsimp [T]; positivity
  have bound : 26*(l2 a.val)^2 < T*ε^2 := by
    dsimp [T]
    rw [add_mul,div_mul_cancel₀ _ (sq_pos_of_pos he).ne']
    linarith [sq_pos_of_pos he]
  obtain ⟨t,ht,small⟩ := entry_on_prefix a he hn (by simp [before,life]) bound
  let X (s : ℝ) := minusOne (PeriodicIVP.flow.value a s).val
  have c : ContinuousOn X (Icc 0 (t+1)) := by
    have h := (self_masses a (b := 0) (T := t+1) le_rfl (by linarith [ht.1]) (by simp [before,life])).1
    simpa only [zero_add] using h
  obtain ⟨δ,hδ,close⟩ := Metric.continuousWithinAt_iff.mp (c t ⟨ht.1,by linarith⟩) (ε-X t) (by exact sub_pos.mpr small)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show t < t+min δ 1 by linarith [lt_min hδ zero_lt_one])
  have d : (q:ℝ)-t < δ := by linarith [min_le_left δ (1:ℝ)]
  have m : (q:ℝ) ∈ Icc 0 (t+1) := ⟨ht.1.trans hq.le,by linarith [min_le_right δ (1:ℝ)]⟩
  have hx := close m (by rwa [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hq.le)])
  rw [Real.dist_eq] at hx
  refine ⟨q,by exact_mod_cast ht.1.trans_lt hq,?_⟩
  change X q < ε
  linarith [(abs_lt.mp hx).2]

theorem rational_small_breakdown (a : State) {m : ℝ} (life : PeriodicIVP.flow.limit a = some m)
    {ε : ℝ} (he : 0 < ε) :
    ∃ h : ℚ, 0 < h ∧ (h:ℝ) < m ∧ Real.exp (-flowAction a h) < ε := by
  obtain ⟨t,ht,live,small⟩ := (exactWeight a).approximate ε he
  change Real.exp (-flowAction a t) < observable a + ε at small
  rw [zero_of_breakdown a life,zero_add] at small
  obtain ⟨q,lo,hi⟩ := exists_rat_btwn (live.2 m life)
  have mQ : (q:ℝ) ∈ (flowPrefix a).attained := ⟨ht.trans lo.le,by simp [before,life,hi]⟩
  have mono := (flowPrefix a).mono live mQ lo.le
  exact ⟨q,by exact_mod_cast ht.trans_lt lo,hi,
    (Real.exp_le_exp.mpr (neg_le_neg mono)).trans_lt small⟩

/-- Either a cheap weight or a cheap terminal norm suffices for a narrow
finite interval. Both errors use the same priced reference. -/
theorem enclosure_width {p C x ε : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hx : 0 ≤ x) (err : C < ε/4) (cheap : p < ε/2 ∨ x < ε/6) :
    min 1 (p+C) - max 0 (p*(1-3*x)-C) < ε := by
  rcases cheap with h | h
  · linarith [min_le_right 1 (p+C), le_max_left 0 (p*(1-3*x)-C), mul_nonneg hp hx,
      show 0 < ε by linarith]
  · have hpx := mul_le_of_le_one_left hx hp1
    nlinarith [min_le_right 1 (p+C),le_max_right 0 (p*(1-3*x)-C)]

end
end Toromi.Lifetime
