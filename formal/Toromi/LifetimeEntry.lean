import Toromi.GlobalControlFlow
import Toromi.GlobalControlWindow

namespace Toromi.Lifetime
open Sobolev GlobalControl PeriodicStability FixedReceiver SuccessorProcedure Real Finset Set
noncomputable section

theorem negative_h1 (v : State) : minusOne v.val ≤ sqrt 52 * sizeAt 1 v.val := by
  apply Real.tsum_le_of_sum_le (fun k => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
  intro S
  let p := profile 1 v.val
  have row (k : Lattice) : negativeRow v.val k ≤ weight k * p k := by
    by_cases h : k=0
    · simp [h,negativeRow,p,profile,v.property.1.1]
    have rc : 0 < radius k := by
      by_contra! z
      apply h
      obtain ⟨i,j,l⟩ := k
      simp [radius] at z
      obtain ⟨rfl,rfl,rfl⟩ := z
      rfl
    have lc := zero_lt_one.trans_le (frequency_gap h)
    have bound := one_div_le_one_div_of_le (sq_pos_of_pos (show (0:ℝ)<radius k by exact_mod_cast rc))
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (radius_le k) 2)
    have eq : (length k)⁻¹ = (1/(length k)^2)*length k := by field_simp
    simpa only [negativeRow,p,profile,pow_one,eq,weight,mul_assoc] using
      mul_le_mul_of_nonneg_right bound (mul_nonneg lc.le (norm_nonneg (v.val k)))
  have incl : S ⊆ cube (S.sup radius) := fun k hk => (mem_cube ..).2 (Finset.le_sup hk)
  have z := (sum_le_sum_of_subset_of_nonneg incl (fun i _ _ => sq_nonneg (weight i))).trans (lattice_bound _)
  have reg := lower_order v.property.1.1 (by decide : 1≤5) v.property.2
  exact (sum_le_sum (fun k _ => row k)).trans ((sum_mul_le_sqrt_mul_sqrt S weight p).trans
    (mul_le_mul (sqrt_le_sqrt z) (sqrt_le_sqrt (reg.sum_le_tsum S (fun _ _ => sq_nonneg _))) (sqrt_nonneg _) (sqrt_nonneg _)))

theorem entry_on_prefix (v : State) {h ε : ℝ} (he : 0<ε) (hh : 0 ≤ h)
    (live : before (PeriodicIVP.flow.limit v) h) (time : 26*(l2 v.val)^2 < h*ε^2) :
    ∃ s ∈ Set.Icc 0 h, minusOne (PeriodicIVP.flow.value v s).val < ε := by
  by_contra! bad
  let E (s : ℝ) := (sizeAt 1 (PeriodicIVP.flow.value v s).val)^2
  have ce : ContinuousOn E (Icc 0 h) := (sobolev_path _ v (by decide : 1≤3) hh live).pow 2
  have low (s : ℝ) (hs : s ∈ Icc 0 h) : ε^2/52 ≤ E s := by
    have b := pow_le_pow_left₀ he.le ((bad s hs).trans (negative_h1 _)) 2
    rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ)≤52)] at b
    dsimp [E]; linarith only [b]
  have pay := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hh
    (continuous_const.intervalIntegrable _ _) (ce.intervalIntegrable_of_Icc hh) low
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at pay
  have bal := FlowEnergy.balance v le_rfl hh live
  rw [PeriodicIVP.flow.initial] at bal
  change _ + 2*(∫ s in (0:ℝ)..h,E s) = (l2 v.val)^2 at bal
  nlinarith only [pay,bal,sq_nonneg (l2 (PeriodicIVP.flow.value v h).val),time]

theorem global_entry (v : State) (life : PeriodicIVP.flow.limit v = none) :
    ∃ s ∈ Set.Icc 0 (1+26*(l2 v.val)^2), minusOne (PeriodicIVP.flow.value v s).val < 1 := by
  apply entry_on_prefix v (by norm_num) (by positivity) (by simp [before,life])
  ring_nf
  linarith

end
end Toromi.Lifetime
