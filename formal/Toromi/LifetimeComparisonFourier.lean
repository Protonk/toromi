import Toromi.GlobalControlRelative

namespace Toromi.Lifetime
open Sobolev PeriodicStability SuccessorProcedure SameSolution GlobalControl Set MeasureTheory
noncomputable section

def stateDifference (u v : State) : State :=
  ⟨u.val-v.val,SuccessorStrong.admissible_sub u.property.1 v.property.1,
    SuccessorStrong.regular_sub u.property.2 v.property.2⟩

theorem difference_cont {I : Set ℝ} {u v : ℝ → State}
    (cu : ContinuousOn (fun t => hilbert3 (u t)) I)
    (cv : ContinuousOn (fun t => hilbert3 (v t)) I) :
    ContinuousOn (fun t => hilbert3 (stateDifference (u t) (v t))) I := by
  apply (cu.sub cv).congr
  intro t _
  apply lp.ext
  funext k
  change length k^3 • ((u t).val k - (v t).val k) = length k^3 • (u t).val k - length k^3 • (v t).val k
  rw [smul_sub]

theorem difference_masses {I : Set ℝ} {u v : ℝ → State}
    (cu : ContinuousOn (fun t => hilbert3 (u t)) I)
    (cv : ContinuousOn (fun t => hilbert3 (v t)) I) :
    ContinuousOn (fun t => minusOne ((u t).val-(v t).val)) I ∧
    ContinuousOn (fun t => wiener ((u t).val-(v t).val)) I ∧
    ContinuousOn (fun t => plusOne ((u t).val-(v t).val)) I :=
  path_masses (difference_cont cu cv) (fun t _ => (stateDifference (u t) (v t)).property.1.1)
    (fun _ _ _ => rfl)

theorem minusOne_nonneg (v : Coeffs) : 0 ≤ minusOne v :=
  tsum_nonneg (fun _ => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))

/-- A smooth reference piece may carry arbitrary Fourier defects, including
modes absent from the reference. The finite-partial-sum price counts all rows. -/
theorem difference_integrated {a b : ℝ} (ab : a ≤ b) (u v : ℝ → State)
    (ρ : ℝ → Coeffs) (r : ℝ → ℝ)
    (cu : ContinuousOn (fun t => hilbert3 (u t)) (Icc a b))
    (cv : ContinuousOn (fun t => hilbert3 (v t)) (Icc a b))
    (cr : ContinuousOn r (Icc a b))
    (du : ∀ t ∈ Ico a b, ∀ k, HasDerivWithinAt (fun s => (u s).val k)
      (vectorField 1 (u t).val k) (Ici t) t)
    (dv : ∀ t ∈ Ico a b, ∀ k, HasDerivWithinAt (fun s => (v s).val k)
      (vectorField 1 (v t).val k + ρ t k) (Ici t) t)
    (price : ∀ t ∈ Ico a b, ∀ S : Finset Lattice, (∑ k ∈ S, negativeRow (ρ t) k) ≤ r t) :
    let w := fun t => (u t).val - (v t).val
    minusOne (w b) + (∫ t in a..b, plusOne (w t)) ≤ minusOne (w a) +
      ∫ t in a..b, wiener (v t).val*wiener (w t) + wiener (w t)^2/2 + r t := by
  intro w
  let n (t : ℝ) (k : Lattice) := bilinear (u t).val (u t).val k-bilinear (v t).val (v t).val k
  let force (t : ℝ) (k : Lattice) := n t k - ρ t k
  have cc := difference_cont cu cv
  have m := difference_masses cu cv
  have am := path_masses cv (fun t _ => (v t).property.1.1) (fun _ _ _ => rfl)
  have sums (t : ℝ) := summable_masses (stateDifference (u t) (v t)).property.1.1
    (lower_order (stateDifference (u t) (v t)).property.1.1 (by decide : 3≤5)
      (stateDifference (u t) (v t)).property.2)
  apply integrated_wiener (w := w) (force := force) ab
  · intro k
    let eval := (lp.evalCLM ℝ (fun _ : Lattice => CVec) 2 k).comp PeriodicL2.unweight
    apply (eval.continuous.comp_continuousOn cc).congr
    intro t _
    exact (PeriodicL2.unweight_modes (stateDifference (u t) (v t)).property.1.1 (fun _ => rfl) k).symm
  · exact ((am.2.1.mul m.2.1).add ((m.2.1.pow 2).div_const 2)).add cr
  · exact fun t _ => (sums t).1
  · exact fun t _ => (sums t).2.2
  · exact m.2.2
  · intro t ht k
    convert! (du t ht k).sub (dv t ht k) using 1
    simp only [w,force,n,Pi.sub_apply,vectorField,PeriodicStability.laplacian,smul_sub,one_smul]
    abel
  · intro t ht S
    have row (k : Lattice) : negativeRow (force t) k ≤ negativeRow (n t) k + negativeRow (ρ t) k := by
      simp only [negativeRow,←mul_add]
      exact mul_le_mul_of_nonneg_left (norm_sub_le ..) (inv_nonneg.mpr (norm_nonneg _))
    have h := wiener_difference (u t) (v t)
    apply (Finset.sum_le_sum (fun k _ => row k)).trans
    rw [Finset.sum_add_distrib]
    exact add_le_add ((h.1.sum_le_tsum S (fun k _ => mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      (norm_nonneg _))).trans h.2) (price t ht S)

end
end Toromi.Lifetime
