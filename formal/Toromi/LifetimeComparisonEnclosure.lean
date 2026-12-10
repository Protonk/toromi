import Toromi.LifetimeComparisonLaw
import Toromi.LifetimeTail

namespace Toromi.Lifetime
open Set Sobolev PeriodicStability SuccessorProcedure GlobalControl
noncomputable section

theorem observable_at_zero (v : State) (hz : v.val = 0) : observable v = 1 := by
  have h : minusOne v.val = 0 := by simp [minusOne,negativeRow,hz]
  have small : minusOne (PeriodicIVP.flow.value v 0).val < 1 := by
    rw [PeriodicIVP.flow.initial,h]; norm_num
  have b := lower_of_small_entry v (flowPrefix v).zero_mem small
  apply le_antisymm (G_le_one _)
  change 1 ≤ observable v
  simpa only [PeriodicIVP.flow.initial,h,flowAction,intervalIntegral.integral_same,mul_zero,
    add_zero,neg_zero,Real.exp_zero] using b

theorem terminal_floor (v : State) : 1 - 3*minusOne v.val ≤ observable v := by
  let zero := stateDifference v v
  have hz : zero.val = 0 := sub_self _
  have h := observable_lipschitz v zero
  rw [observable_at_zero zero hz,hz,sub_zero] at h
  linarith [(abs_le.mp h).1]

/-- Finite scalar enclosure obtained by eliminating the exact terminal observable. -/
theorem observable_enclosure (a b : State) {p C : ℝ} (hp : 0 ≤ p)
    (h : |observable a-p*observable b| ≤ C) :
    observable a ∈ Icc (max 0 (p*(1-3*minusOne b.val)-C)) (min 1 (p+C)) := by
  have floor := mul_le_mul_of_nonneg_left (terminal_floor b) hp
  have ceiling := mul_le_of_le_one_right hp (G_le_one (flowPrefix b))
  change p*observable b ≤ p at ceiling
  exact ⟨max_le (G_nonneg _) (by linarith [(abs_le.mp h).1]),
    le_min (G_le_one _) (by linarith [(abs_le.mp h).2])⟩

end
end Toromi.Lifetime
