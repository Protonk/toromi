import Toromi.GlobalControlTime
import Toromi.GlobalControlTransport

namespace Toromi.GlobalControl
open Sobolev StrongRestart PeriodicStability Finset Set
noncomputable section

private theorem weight_patch (m : Lattice → ℝ) (small : ∀ k ≠ 0, m k ≤ length k)
    (U : Hilbert) (S : Finset Lattice) :
    (∑ k ∈ S, m k * ‖field U k‖) ≤ 8*‖U‖ := by
  have one (k : Lattice) : m k * ‖field U k‖ ≤ weight k * ‖U k‖ := by
    change m k * ‖(length k^3)⁻¹ • U k‖ ≤ _
    have pos : 0 ≤ length k := norm_nonneg _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg pos 3)),←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    by_cases hk : k=0
    · simp [hk,length,vector,EuclideanSpace.norm_eq,Fin.sum_univ_three,weight,radius]
    have r : 0 < radius k := by
      by_contra! z
      apply hk
      obtain ⟨i,j,l⟩ := k
      simp [radius] at z
      obtain ⟨hi,hj,hl⟩ := z
      simp_all
    have e := (zero_lt_one.trans_le (frequency_gap hk)).ne'
    have rat : length k * (length k^3)⁻¹ = 1/(length k)^2 := by field_simp
    calc m k*(length k^3)⁻¹ ≤ length k*(length k^3)⁻¹ :=
           mul_le_mul_of_nonneg_right (small k hk) (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))
         _ = _ := rat
         _ ≤ weight k := one_div_le_one_div_of_le (sq_pos_of_pos (by exact_mod_cast r))
           (pow_le_pow_left₀ (Nat.cast_nonneg _) (radius_le k) 2)
  have incl : S ⊆ cube (S.sup radius) := fun k hk => (mem_cube ..).2 (Finset.le_sup hk)
  have squares : Summable (fun k => ‖U k‖^2) := by
    simpa using (lp.memℓp U).summable (by norm_num : 0 < (2:ENNReal).toReal)
  have sum : ‖U‖^2 = ∑' k, ‖U k‖^2 := by simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) U
  have sizele : size S (fun k => ‖U k‖) ≤ ‖U‖ := by
    apply Real.sqrt_le_iff.mpr ⟨norm_nonneg _,?_⟩
    rw [sum]; exact squares.sum_le_tsum _ (fun k _ => sq_nonneg _)
  exact (Finset.sum_le_sum (fun k _ => one k)).trans
    ((embed_l1 _ S incl _).trans (mul_le_mul_of_nonneg_left sizele (by norm_num)))

private theorem mass_sum (m : Lattice → ℝ) (nn : ∀ k, 0 ≤ m k) (small : ∀ k ≠ 0, m k ≤ length k) (U : Hilbert) :
    Summable (fun k => m k*‖field U k‖) :=
  summable_of_sum_le (fun k => mul_nonneg (nn k) (norm_nonneg _)) (weight_patch m small U)

private theorem mass_continuous (m : Lattice → ℝ) (nn : ∀ k, 0 ≤ m k) (small : ∀ k ≠ 0, m k ≤ length k) :
    Continuous (fun U : Hilbert => ∑' k, m k*‖field U k‖) := by
  let F (U : Hilbert) := ∑' k, m k*‖field U k‖
  have sums := mass_sum m nn small
  have diff (x y : Hilbert) : F x-F y ≤ 8*‖x-y‖ := by
    have row (k : Lattice) : m k*‖field x k‖-m k*‖field y k‖ ≤ m k*‖field (x-y) k‖ := by
      rw [←mul_sub]
      change _ ≤ m k*‖(PeriodicL2.unweight (x-y)) k‖
      rw [map_sub]
      exact mul_le_mul_of_nonneg_left (norm_sub_norm_le ..) (nn k)
    change (∑' _, _) - (∑' _, _) ≤ _
    rw [←(sums x).tsum_sub (sums y)]
    exact (((sums x).sub (sums y)).tsum_le_tsum row (sums (x-y))).trans
      (Real.tsum_le_of_sum_le (fun k => mul_nonneg (nn k) (norm_nonneg _)) (weight_patch m small (x-y)))
  have lips : LipschitzWith 8 F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,dist_eq_norm,abs_le]
    change -(8*‖x-y‖) ≤ F x-F y ∧ F x-F y ≤ _
    exact ⟨by have h := diff y x; rw [norm_sub_rev] at h; linarith, diff x y⟩
  exact lips.continuous

private theorem negative_le (k : Lattice) (nz : k ≠ 0) : (length k)⁻¹ ≤ length k :=
  (inv_le_one_of_one_le₀ (frequency_gap nz)).trans (frequency_gap nz)

theorem summable_masses {w : Coeffs} (zero : w 0=0) (reg : regular 3 w) :
    Summable (negativeRow w) ∧ Summable (fun k => ‖w k‖) ∧ Summable (profile 1 w) := by
  let U := pack 3 w reg
  have f : field U = w := funext (PeriodicL2.unweight_modes zero (fun _ => rfl))
  have x := mass_sum (fun k => (length k)⁻¹) (fun k => inv_nonneg.mpr (norm_nonneg _)) negative_le U
  have y := mass_sum (fun _ => 1) (fun _ => zero_le_one) (fun _ hk => frequency_gap hk) U
  have z := mass_sum length (fun _ => norm_nonneg _) (fun _ _ => le_rfl) U
  rw [f] at x y z
  exact ⟨x,by simpa only [one_mul] using y,by change Summable (fun k => length k^1*‖w k‖); simpa only [pow_one] using z⟩

/-- The three Wiener sums used by the comparison are continuous on any H³ path.
At a fresh clock this uses only the supplied field and its own trajectory. -/
theorem path_masses {I : Set ℝ} {w : ℝ → Coeffs} {U : ℝ → Hilbert}
    (cu : ContinuousOn U I) (zero : ∀ t ∈ I, w t 0=0)
    (modes : ∀ t ∈ I, ∀ k, U t k = weighted 3 (w t) k) :
    ContinuousOn (fun t => minusOne (w t)) I ∧ ContinuousOn (fun t => wiener (w t)) I ∧
    ContinuousOn (fun t => plusOne (w t)) I := by
  have f (t) (ht : t ∈ I) : field (U t) = w t := funext (PeriodicL2.unweight_modes (zero t ht) (modes t ht))
  have c (m : Lattice → ℝ) (nn : ∀ k, 0 ≤ m k) (small : ∀ k ≠ 0, m k ≤ length k) :
      ContinuousOn (fun t => ∑' k, m k*‖w t k‖) I := by
    apply ((mass_continuous m nn small).comp_continuousOn cu).congr
    intro t ht; simp only [Function.comp_apply,f t ht]
  refine ⟨c _ (fun _ => inv_nonneg.mpr (norm_nonneg _)) negative_le,?_,?_⟩
  · simpa only [one_mul,wiener] using c (fun _ => 1) (fun _ => zero_le_one) (fun _ hk => frequency_gap hk)
  · simpa only [plusOne,profile,pow_one] using c length (fun _ => norm_nonneg _) (fun _ _ => le_rfl)

end
end Toromi.GlobalControl
