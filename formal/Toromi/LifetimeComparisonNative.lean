import Toromi.LifetimeComparisonFlow
import Toromi.LifetimeComparisonFourier
import Toromi.LifetimeRestart

namespace Toromi.Lifetime
open Set Sobolev SuccessorProcedure PeriodicStability GlobalControl
noncomputable section

def trajectoryDistance (a : State) (v : ℝ → State) (t : ℝ) : ℝ :=
  minusOne ((PeriodicIVP.flow.value a t).val - (v t).val)

theorem observable_lipschitz_of_prefix (a b : State)
    (localBound : ∀ T, 0 ≤ T → before (PeriodicIVP.flow.limit a) T → before (PeriodicIVP.flow.limit b) T →
      (∀ s ∈ Icc 0 T, trajectoryDistance a (PeriodicIVP.flow.value b) s ≤ 1/3) →
      |Real.exp (-flowAction b T)-Real.exp (-flowAction a T)| +
        3*Real.exp (-flowAction b T)*trajectoryDistance a (PeriodicIVP.flow.value b) T ≤
          3*minusOne (a.val-b.val)) :
    |observable a-observable b| ≤ 3*minusOne (a.val-b.val) := by
  rw [abs_sub_comm]
  apply lifetime_comparison (exactWeight b) (exactWeight a) (trajectoryDistance a (PeriodicIVP.flow.value b))
  · simp only [trajectoryDistance,PeriodicIVP.flow.initial,le_refl]
  · exact fun _ _ => minusOne_nonneg _
  · intro T hT hb ha
    exact (difference_masses (PeriodicIVP.flow.continuous3 a T hT ha.2)
      (PeriodicIVP.flow.continuous3 b T hT hb.2)).1
  · exact fun T hT hb ha => localBound T hT ha.2 hb.2

theorem terminal_product_bound {q p A B x : ℝ} (hp : 0 ≤ p) (hA : 0 ≤ A) (hA1 : A ≤ 1)
    (lip : |A-B| ≤ 3*x) : |q*A-p*B| ≤ |p-q|+3*p*x := by
  calc
    _ = |(q-p)*A+p*(A-B)| := by congr 1; ring
    _ ≤ |(q-p)*A|+|p*(A-B)| := abs_add_le ..
    _ = |p-q| * A+p*|A-B| := by rw [abs_mul,abs_mul,abs_of_nonneg hA,abs_of_nonneg hp,abs_sub_comm q]
    _ ≤ _ := by nlinarith [mul_le_of_le_one_right (abs_nonneg (p-q)) hA1,mul_le_mul_of_nonneg_left lip hp]

theorem observable_residual_of_prefix (a : State) (v : ℝ → State) (p : ℝ → ℝ) {H C : ℝ}
    (hH : 0 ≤ H) (hC : 3*minusOne (a.val-(v 0).val) ≤ C)
    (hp : 0 ≤ p H) (hp1 : p H ≤ 1) (mono : AntitoneOn p (Icc 0 H))
    (cv : ContinuousOn (fun t => hilbert3 (v t)) (Icc 0 H))
    (localBound : ∀ T ∈ Icc 0 H, before (PeriodicIVP.flow.limit a) T →
      (∀ s ∈ Icc 0 T, trajectoryDistance a v s ≤ 1/3) →
      |p T-Real.exp (-flowAction a T)|+3*p T*trajectoryDistance a v T ≤ C)
    (terminalLip : before (PeriodicIVP.flow.limit a) H →
      |observable (PeriodicIVP.flow.value a H)-observable (v H)| ≤ 3*trajectoryDistance a v H) :
    |observable a-p H*observable (v H)| ≤ C := by
  apply finite_comparison (exactWeight a) (trajectoryDistance a v) p hH
  · simpa only [trajectoryDistance,PeriodicIVP.flow.initial] using hC
  · exact fun _ _ => minusOne_nonneg _
  · exact G_nonneg _
  · exact G_le_one _
  · exact hp
  · exact hp1
  · exact mono
  · intro T ht live
    exact (difference_masses (PeriodicIVP.flow.continuous3 a T ht.1 live.2)
      (cv.mono (Icc_subset_Icc_right ht.2))).1
  · exact fun T ht live => localBound T ht live.2
  · intro live
    change |observable a-p H*observable (v H)| ≤ _
    rw [observable_restart a live]
    exact terminal_product_bound hp (G_nonneg _) (G_le_one _) (terminalLip live.2)

end
end Toromi.Lifetime
