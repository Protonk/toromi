import Toromi.LifetimeEntry

namespace Toromi.Lifetime
open GlobalControl Sobolev PeriodicStability SuccessorProcedure Finset Real
noncomputable section

/-- Squared tail multiplier for an inverse-length reading of an H⁵ ball. -/
def tailSquare (N : ℕ) : ℝ := 26/(9*(N:ℝ)^9)

private def sixth (k : Lattice) : ℝ := 1/(radius k : ℝ)^6

private theorem annulus_sum (N m : ℕ) (hN : 0 < N) (hm : N ≤ m) :
    (∑ k ∈ cube m \ cube N, (sixth k)^2) ≤ tailSquare N - tailSquare m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have sub : cube m ⊆ cube (m+1) := fun k hk => (mem_cube ..).2 (Nat.le_succ_of_le ((mem_cube ..).1 hk))
    have incl : cube N ⊆ cube m := fun k hk => (mem_cube ..).2 (((mem_cube ..).1 hk).trans hm)
    have card : ((cube (m+1) \ cube m).card : ℝ) = 24*((m:ℝ)+1)^2+2 := by
      rw [card_sdiff_of_subset sub,Nat.cast_sub (Finset.card_le_card sub),card_cube,card_cube]
      push_cast; ring
    have shell (k : Lattice) (hk : k ∈ cube (m+1) \ cube m) :
        (sixth k)^2 = 1/((m:ℝ)+1)^12 := by
      obtain ⟨a,b⟩ := mem_sdiff.mp hk
      rw [mem_cube] at a b
      have eq : radius k = m+1 := by omega
      simp [sixth,eq,←pow_mul]
    have subdiff : cube m \ cube N ⊆ cube (m+1) \ cube N := fun k hk => mem_sdiff.mpr ⟨sub (mem_sdiff.mp hk).1,(mem_sdiff.mp hk).2⟩
    have add := Finset.sum_sdiff (f := fun k => (sixth k)^2) subdiff
    have diff : (cube (m+1) \ cube N) \ (cube m \ cube N) = cube (m+1) \ cube m := by
      ext k
      simp only [mem_sdiff]
      have hz : k ∈ cube N → k ∈ cube m := fun h => incl h
      tauto
    rw [diff,sum_congr rfl shell,sum_const,nsmul_eq_mul,card] at add
    have h : (0:ℝ)<m := by exact_mod_cast (hN.trans_le hm)
    have step : (24*((m:ℝ)+1)^2+2)*(1/((m:ℝ)+1)^12) ≤ tailSquare m-tailSquare (m+1) := by
      unfold tailSquare
      push_cast
      field_simp
      apply sub_nonneg.mp
      ring_nf
      positivity
    linarith

theorem finite_tail (S : Finset Lattice) {N : ℕ} (hN : 0 < N)
    (outside : ∀ k ∈ S, k ∉ cube N) (v : State) :
    (∑ k ∈ S, negativeRow v.val k) ≤ sqrt (tailSquare N) * sizeAt 5 v.val := by
  let M := max N (S.sup radius)
  have incl : S ⊆ cube M \ cube N := fun k hk => mem_sdiff.mpr
    ⟨(mem_cube ..).2 ((Finset.le_sup hk).trans (le_max_right ..)),outside k hk⟩
  have sq := (sum_le_sum_of_subset_of_nonneg incl (fun i _ _ => sq_nonneg (sixth i))).trans
    (annulus_sum N M hN (le_max_left ..))
  have nn : 0 ≤ tailSquare M := by unfold tailSquare; positivity
  have row (k : Lattice) (hk : k ∈ S) : negativeRow v.val k ≤ sixth k * profile 5 v.val k := by
    have hr : N < radius k := by simpa [mem_cube] using outside k hk
    have pos : (0:ℝ)<radius k := by exact_mod_cast (hN.trans hr)
    have lp := pos.trans_le (radius_le k)
    have base := pow_le_pow_left₀ pos.le (radius_le k) 6
    have cmp : (length k)⁻¹ ≤ sixth k*(length k)^5 := by
      unfold sixth
      field_simp
      nlinarith only [base]
    simpa only [negativeRow,profile,mul_assoc] using mul_le_mul_of_nonneg_right cmp (norm_nonneg (v.val k))
  exact (sum_le_sum row).trans ((sum_mul_le_sqrt_mul_sqrt S sixth (profile 5 v.val)).trans
    (mul_le_mul (sqrt_le_sqrt (sq.trans (sub_le_self _ nn)))
      (sqrt_le_sqrt (v.property.2.sum_le_tsum S (fun _ _ => sq_nonneg _))) (sqrt_nonneg _) (sqrt_nonneg _)))

/-- Price all unmeasured signed rows plus the discrepancies measured on the cube. -/
theorem measured_distance (u v : State) {N : ℕ} (hN : 0 < N) :
    minusOne (u.val-v.val) ≤ (∑ k ∈ cube N, negativeRow (u.val-v.val) k) +
      sqrt (tailSquare N)*(sizeAt 5 u.val+sizeAt 5 v.val) := by
  apply Real.tsum_le_of_sum_le (fun k => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
  intro S
  have sub : S ∩ cube N ⊆ S := inter_subset_left
  have diff : S \ (S ∩ cube N) = S \ cube N := by ext; simp
  have add := Finset.sum_sdiff (f := fun k => negativeRow (u.val-v.val) k) sub
  rw [diff] at add
  have low := sum_le_sum_of_subset_of_nonneg (inter_subset_right (s₁ := S) (s₂ := cube N))
    (f := fun k => negativeRow (u.val-v.val) k)
    (fun k _ _ => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
  have out (k : Lattice) (hk : k ∈ S \ cube N) := (mem_sdiff.mp hk).2
  have row (k : Lattice) : negativeRow (u.val-v.val) k ≤ negativeRow u.val k + negativeRow v.val k := by
    unfold negativeRow
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le ..) (inv_nonneg.mpr (norm_nonneg _))
  have high := sum_le_sum (s := S \ cube N) (fun k _ => row k)
  rw [sum_add_distrib] at high
  change (∑ k ∈ S, negativeRow (u.val-v.val) k) ≤ _
  rw [mul_add]
  linarith only [add,low,high,finite_tail _ hN out u,finite_tail _ hN out v]

end
end Toromi.Lifetime
