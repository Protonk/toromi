import Toromi.LifetimeTableState
import Toromi.LifetimeTableDerivative

namespace Toromi.Lifetime.Approximation
open Sobolev PeriodicStability Polynomial Finset Set
section

/-- Coefficient majorant in nonnegative physical time. -/
def polyBound (p : Polynomial ℚ) (H : ℚ) : ℚ :=
  ∑ i ∈ range (p.natDegree+1), |p.coeff i| * |H|^i

theorem polyBound_spec (p : Polynomial ℚ) {H : ℚ} {t : ℝ} (ht : t ∈ Icc 0 (H:ℝ)) :
    |(realPoly p).eval t| ≤ (polyBound p H : ℝ) := by
  have h : (realPoly p).natDegree < p.natDegree+1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_map_le ..)
  rw [Polynomial.eval_eq_sum_range' h]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  unfold polyBound
  push_cast
  apply sum_le_sum
  intro i _
  simp only [realPoly,coeff_map,abs_mul,abs_pow,abs_of_nonneg ht.1]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact pow_le_pow_left₀ ht.1 (ht.2.trans (le_abs_self _)) _

def Table.rowBound (P : Table) (H : ℚ) : ℚ :=
  ∑ k : ↥P.support, ∑ j : Fin 3, (polyBound (P.rows k j false) H + polyBound (P.rows k j true) H)

private theorem pb_nonneg (p : Polynomial ℚ) (H : ℚ) : 0 ≤ polyBound p H :=
  sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _))

theorem Table.rowBound_nonneg (P : Table) (H : ℚ) : 0 ≤ P.rowBound H :=
  sum_nonneg (fun _ _ => sum_nonneg fun _ _ => add_nonneg (pb_nonneg ..) (pb_nonneg ..))

theorem Table.raw_bound (P : Table) {H : ℚ} {t : ℝ} (ht : t ∈ Icc 0 (H:ℝ)) (k : Lattice) :
    ‖P.raw t k‖ ≤ (P.rowBound H:ℝ) := by
  by_cases h : k ∈ P.support
  · let v := P.raw t k
    have one (j : Fin 3) : ‖v j‖ ≤
        (polyBound (P.rows ⟨k,h⟩ j false) H:ℝ) + (polyBound (P.rows ⟨k,h⟩ j true) H:ℝ) := by
      apply (Complex.norm_le_abs_re_add_abs_im (v j)).trans
      simpa only [v,Table.raw,h,dif_pos,PiLp.toLp_apply] using add_le_add
        (polyBound_spec (P.rows ⟨k,h⟩ j false) ht) (polyBound_spec (P.rows ⟨k,h⟩ j true) ht)
    have total : ‖v‖ ≤ ∑ j, ‖v j‖ := by
      rw [EuclideanSpace.norm_eq]
      exact Real.sqrt_le_iff.mpr ⟨sum_nonneg (fun j _ => norm_nonneg _),
        sum_sq_le_sq_sum_of_nonneg fun j _ => norm_nonneg (v j)⟩
    apply (total.trans (sum_le_sum (fun j _ => one j))).trans
    unfold Table.rowBound
    push_cast
    apply single_le_sum (f := fun l : ↥P.support => ∑ j : Fin 3, ((polyBound (P.rows l j false) H:ℝ) + (polyBound (P.rows l j true) H:ℝ)))
      (a := ⟨k,h⟩) _ (mem_univ _)
    intro i _
    exact sum_nonneg fun _ _ => add_nonneg (by exact_mod_cast pb_nonneg ..) (by exact_mod_cast pb_nonneg ..)
  · rw [Table.raw,dif_neg h,norm_zero]; exact_mod_cast P.rowBound_nonneg H

theorem Table.read_bound (P : Table) {H : ℚ} {t : ℝ} (ht : t ∈ Icc 0 (H:ℝ)) (k : Lattice) :
    ‖P.read t k‖ ≤ (P.rowBound H:ℝ) := by
  by_cases z : k = 0
  · simp [Table.read,repair,z]; exact_mod_cast P.rowBound_nonneg H
  rw [Table.read,repair,if_neg z,norm_smul,show ‖(1/2:ℝ)‖ = 1/2 by norm_num]
  have row (j : Lattice) : ‖projector j (P.raw t j)‖ ≤ (P.rowBound H:ℝ) :=
    (LocalH3.projection_norm j _).trans (P.raw_bound ht j)
  have h := norm_add_le (projector k (P.raw t k)) (conjugate (projector (-k) (P.raw t (-k))))
  rw [conjugate_norm] at h
  linarith [row k,row (-k)]

theorem Table.row_lipschitz (P : Table) {H : ℚ} {a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) (hb : b ≤ (H:ℝ)) (k : Lattice) :
    ‖P.read b k-P.read a k‖ ≤ (P.derivative.rowBound H:ℝ)*(b-a) :=
  norm_image_sub_le_of_norm_deriv_le_segment' (fun r _ => (P.read_diff r k).hasDerivWithinAt)
    (fun _ hr => P.derivative.read_bound ⟨ha.trans hr.1,hr.2.le.trans hb⟩ k) b ⟨ab,le_rfl⟩

end
end Toromi.Lifetime.Approximation
