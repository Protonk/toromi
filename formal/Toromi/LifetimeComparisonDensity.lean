import Toromi.LifetimeComparisonLaw

namespace Toromi.Lifetime
open Set Sobolev PeriodicStability SuccessorProcedure GlobalControl MeasureTheory Filter
open scoped Topology
noncomputable section

/-- An explicit price for how a uniform Wiener approximation changes a finite
action. The comparison uses the true exponential multiplier at the horizon. -/
theorem action_approx {H K e : ℝ} (hH : 0 ≤ H) (he : 0 ≤ e) (A U : ℝ → ℝ)
    (cA : ContinuousOn A (Icc 0 H)) (cU : ContinuousOn U (Icc 0 H))
    (bounds : ∀ t ∈ Icc 0 H, 0 ≤ A t ∧ 0 ≤ U t ∧ U t ≤ K ∧ |A t-U t| ≤ e) :
    |(∫ t in 0..H, A t^2) - ∫ t in 0..H, U t^2| ≤ (2*K+e)*e*H := by
  rw [← intervalIntegral.integral_sub (f := fun t => A t^2) (g := fun t => U t^2) ((cA.pow 2).intervalIntegrable_of_Icc hH)
    ((cU.pow 2).intervalIntegrable_of_Icc hH)]
  have est := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := H)
    (f := fun t => A t^2-U t^2) (C := (2*K+e)*e) (by
      rw [uIoc_of_le hH]
      intro t ht
      obtain ⟨ap,up,uk,gap⟩ := bounds t ⟨ht.1.le,ht.2⟩
      rw [Real.norm_eq_abs,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg ap up)]
      have b : A t+U t ≤ 2*K+e := by linarith [(abs_le.mp gap).2]
      nlinarith only [mul_le_mul gap b (add_nonneg ap up) he])
  simpa [Real.norm_eq_abs,abs_of_nonneg hH] using est

/-- Density of uniformly close values and continuous first derivatives implies
arbitrarily close physical prefix weights, without a rate for the true solution. -/
theorem weight_tolerance (a : State) {H ε : ℝ} (hH : 0 ≤ H)
    (live : before (PeriodicIVP.flow.limit a) H) (he : 0 < ε) :
    ∃ d > (0:ℝ), ∀ A : ℝ → ℝ, ContinuousOn A (Icc 0 H) →
      (∀ t ∈ Icc 0 H, 0 ≤ A t ∧ |A t-wiener (PeriodicIVP.flow.value a t).val| ≤ d) →
      |pathWeight A H-Real.exp (-flowAction a H)| < ε := by
  let U (t : ℝ) := wiener (PeriodicIVP.flow.value a t).val
  have cU : ContinuousOn U (Icc 0 H) :=
    (path_masses (PeriodicIVP.flow.continuous3 a H hH live)
      (fun t _ => (PeriodicIVP.flow.value a t).property.1.1) (fun _ _ _ => rfl)).2.1
  obtain ⟨K,hK⟩ := isCompact_Icc.bddAbove_image cU
  have uk (t : ℝ) (ht : t ∈ Icc 0 H) : U t ≤ K := hK (mem_image_of_mem _ ht)
  have kp : 0 ≤ K := (tsum_nonneg (fun _ => norm_nonneg _)).trans (uk 0 ⟨le_rfl,hH⟩)
  obtain ⟨δ,hδ,expclose⟩ := Metric.continuousAt_iff.mp (Real.continuous_exp.continuousAt
    (x := -flowAction a H)) ε he
  let D := (2*K+1)*(H+1)
  have dp : 0 < D := mul_pos (by linarith) (by linarith)
  let d := min 1 (δ/(2*D))
  have hd : 0 < d := lt_min zero_lt_one (div_pos hδ (by linarith))
  refine ⟨d,hd,?_⟩
  intro A cA bound
  have ac := action_approx hH hd.le A U cA cU (fun t ht => ⟨(bound t ht).1,
    tsum_nonneg (fun _ => norm_nonneg _),uk t ht,(bound t ht).2⟩)
  have dm : d ≤ 1 := min_le_left ..
  have dd : 2*D*d ≤ δ := by
    have hh := (le_div_iff₀ (by linarith : 0 < 2*D)).mp (show d ≤ δ/(2*D) from min_le_right ..)
    linarith
  apply expclose
  rw [Real.dist_eq,neg_sub_neg,abs_sub_comm]
  change |(∫ t in 0..H,A t^2)-(∫ t in 0..H,U t^2)| < δ
  apply ac.trans_lt
  have bnd : (2*K+d)*H ≤ D := mul_le_mul (by linarith) (by linarith) hH (by linarith)
  nlinarith only [mul_le_mul_of_nonneg_right bnd hd.le,dd,hδ]

theorem negative_sub_sum {f g : Coeffs} (sf : Summable (negativeRow f)) (sg : Summable (negativeRow g)) :
    Summable (negativeRow (f-g)) ∧ minusOne (f-g) ≤ minusOne f + minusOne g := by
  have row (k : Lattice) : negativeRow (f-g) k ≤ negativeRow f k + negativeRow g k := by
    simp only [negativeRow,←mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le ..) (inv_nonneg.mpr (norm_nonneg _))
  have s := Summable.of_nonneg_of_le (fun k => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) row (sf.add sg)
  exact ⟨s,(s.tsum_le_tsum row (sf.add sg)).trans_eq (sf.tsum_add sg)⟩

theorem minusOne_le_wiener (u : State) : minusOne u.val ≤ wiener u.val := by
  have sm := summable_masses u.property.1.1 (lower_order u.property.1.1 (by decide : 3≤5) u.property.2)
  apply sm.1.tsum_le_tsum _ sm.2.1
  intro k
  by_cases h : k = 0
  · subst k; simp [negativeRow,u.property.1.1]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (frequency_gap h))

end
end Toromi.Lifetime
