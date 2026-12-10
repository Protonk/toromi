import Toromi.LifetimeComparisonWeight
import Toromi.LifetimeDiscount

namespace Toromi.Lifetime
open Set Sobolev SuccessorProcedure PeriodicStability GlobalControl MeasureTheory
noncomputable section

/-- Apply the stopped estimate to the native solution and a reference obeying
the full coefficient equation with a priced defect on one smooth piece. -/
theorem trajectory_stopped (a : State) (v : ℝ → State) (ρ : ℝ → Coeffs) (r : ℝ → ℝ)
    {T : ℝ} (hT : 0 ≤ T) (live : before (PeriodicIVP.flow.limit a) T)
    (cv : ContinuousOn (fun t => hilbert3 (v t)) (Icc 0 T)) (cr : ContinuousOn r (Icc 0 T))
    (dv : ∀ t ∈ Ico 0 T, ∀ k, HasDerivWithinAt (fun s => (v s).val k)
      (vectorField 1 (v t).val k + ρ t k) (Ici t) t)
    (price : ∀ t ∈ Ico 0 T, ∀ S : Finset Lattice, (∑ k ∈ S, negativeRow (ρ t) k) ≤ r t)
    (stop : ∀ t ∈ Icc 0 T, trajectoryDistance a v t ≤ 1/3) :
    let p := pathWeight (fun t => wiener (v t).val)
    |p T - Real.exp (-flowAction a T)| + 3*p T*trajectoryDistance a v T ≤
      3*minusOne (a.val-(v 0).val) + 3*∫ t in 0..T, p t*r t := by
  intro p
  let u := PeriodicIVP.flow.value a
  let A (t : ℝ) := wiener (v t).val
  let U (t : ℝ) := wiener (u t).val
  let y (t : ℝ) := wiener ((u t).val-(v t).val)
  let z (t : ℝ) := plusOne ((u t).val-(v t).val)
  have cu := PeriodicIVP.flow.continuous3 a T hT live
  have cm := difference_masses cu cv
  have cA := (path_masses cv (fun t _ => (v t).property.1.1) (fun _ _ _ => rfl)).2.1
  have cU := (path_masses cu (fun t _ => (u t).property.1.1) (fun _ _ _ => rfl)).2.1
  have dp := pathWeight_regular hT cA
  have dq := pathWeight_regular hT cU
  have h := stopped_discount hT A U (trajectoryDistance a v) y z r p (pathWeight U)
    cA cm.1 cm.2.1 cm.2.2 cr dp.1 dq.1 (pathWeight_zero _) (pathWeight_zero _)
    (fun t _ => ⟨tsum_nonneg (fun _ => norm_nonneg _),tsum_nonneg (fun _ => norm_nonneg _),
      minusOne_nonneg _,tsum_nonneg (fun _ => norm_nonneg _),
      tsum_nonneg (fun _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)),(pathWeight_pos _ _).le⟩)
    (fun t ht => ⟨wiener_interpolation (stateDifference (u t) (v t)),wiener_gap (u t) (v t),stop t ht⟩)
    dp.2 dq.2 (by
      intro s t hs hst ht
      have subI : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs ht
      have subR : Ico s t ⊆ Ico 0 T := fun j hj => ⟨hs.trans hj.1,hj.2.trans_le ht⟩
      exact difference_integrated hst u v ρ r (cu.mono subI) (cv.mono subI) (cr.mono subI)
        (fun j hj k => OpeningWeight.coefficient_right _ a k (subR hj).1
          (fun n hn => (subR hj).2.trans (live n hn))) (fun j hj => dv j (subR hj))
        (fun j hj => price j (subR hj)))
  change |p T - Real.exp (-flowAction a T)| + 3*p T*trajectoryDistance a v T ≤ _ at h
  simpa only [trajectoryDistance,PeriodicIVP.flow.initial,mul_assoc,intervalIntegral.integral_const_mul] using h

/-- Uniform Lipschitz estimate for the attained-time lifetime observable. -/
theorem observable_lipschitz (a b : State) :
    |observable a-observable b| ≤ 3*minusOne (a.val-b.val) := by
  apply observable_lipschitz_of_prefix
  intro T hT la lb stop
  have h := trajectory_stopped a (PeriodicIVP.flow.value b) (fun _ _ => 0) (fun _ => 0)
    hT la (PeriodicIVP.flow.continuous3 b T hT lb) continuousOn_const
    (by
      intro t ht k
      simpa only [add_zero] using (OpeningWeight.coefficient_right PeriodicIVP.flow b k ht.1
        (fun n hn => ht.2.trans (lb n hn))))
    (fun _ _ _ => by simp [negativeRow]) stop
  simpa only [pathWeight,flowAction,flowDensity,mul_zero,intervalIntegral.integral_zero,add_zero,PeriodicIVP.flow.initial] using h

/-- A full discounted residual price on a regular reference yields an estimate
of the actual observable even when its maximal trajectory ends before H. -/
theorem observable_residual (a : State) (v : ℝ → State) (ρ : ℝ → Coeffs) (r : ℝ → ℝ)
    {H : ℝ} (hH : 0 ≤ H) (cv : ContinuousOn (fun t => hilbert3 (v t)) (Icc 0 H))
    (cr : ContinuousOn r (Icc 0 H)) (rn : ∀ t ∈ Icc 0 H, 0 ≤ r t)
    (dv : ∀ t ∈ Ico 0 H, ∀ k, HasDerivWithinAt (fun s => (v s).val k)
      (vectorField 1 (v t).val k + ρ t k) (Ici t) t)
    (price : ∀ t ∈ Ico 0 H, ∀ S : Finset Lattice, (∑ k ∈ S, negativeRow (ρ t) k) ≤ r t) :
    let p := pathWeight (fun t => wiener (v t).val)
    |observable a - p H*observable (v H)| ≤
      3*minusOne (a.val-(v 0).val) + 3*∫ t in 0..H, p t*r t := by
  intro p
  have cA := (path_masses cv (fun t _ => (v t).property.1.1) (fun _ _ _ => rfl)).2.1
  have mono := pathWeight_antitone cA
  have cp := (pathWeight_regular hH cA).1
  have nn (t : ℝ) (ht : t ∈ Icc 0 H) := mul_nonneg (pathWeight_pos (fun s => wiener (v s).val) t).le (rn t ht)
  have int0 := intervalIntegral.integral_nonneg (μ := volume) hH nn
  apply observable_residual_of_prefix a v p hH (by linarith) (pathWeight_pos _ _).le
    (by simpa only [pathWeight_zero] using mono (Set.left_mem_Icc.mpr hH) (Set.right_mem_Icc.mpr hH) hH)
    mono cv
  · intro T ht live stop
    have subI : Icc 0 T ⊆ Icc 0 H := Icc_subset_Icc_right ht.2
    have subR : Ico 0 T ⊆ Ico 0 H := fun j hj => ⟨hj.1,hj.2.trans_le ht.2⟩
    have h := trajectory_stopped a v ρ r ht.1 live (cv.mono subI) (cr.mono subI)
      (fun t h => dv t (subR h)) (fun t h => price t (subR h)) stop
    have hi : (∫ t in 0..T, p t*r t) ≤ ∫ t in 0..H, p t*r t := by
      have add := intervalIntegral.integral_add_adjacent_intervals
        (((cp.mul cr).mono subI).intervalIntegrable_of_Icc (μ := volume) ht.1)
        (((cp.mul cr).mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2)
      have pos := intervalIntegral.integral_nonneg (μ := volume) ht.2
        (fun s hs => nn s ⟨ht.1.trans hs.1,hs.2⟩)
      exact add ▸ le_add_of_nonneg_right pos
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 3)))
  · exact fun _ => observable_lipschitz _ _

end
end Toromi.Lifetime
