import Toromi.LifetimeComparisonProjection

namespace Toromi.Lifetime
open Set Sobolev PeriodicStability SuccessorProcedure GlobalControl
noncomputable section

def cubeCost (n : ℕ) : ℝ := ∑ k ∈ cube n, (1+length k+length k^5+(length k)⁻¹)

theorem cubeCost_nonneg (n : ℕ) : 0 ≤ cubeCost n :=
  Finset.sum_nonneg (fun k _ => by have hn : 0 ≤ length k := norm_nonneg _; positivity)

theorem cube_mass_le {f g : Coeffs} {n : ℕ} {δ : ℝ} (m : Lattice → ℝ)
    (nn : ∀ k, 0 ≤ m k) (mle : ∀ k, m k ≤ 1+length k+length k^5+(length k)⁻¹)
    (close : ∀ k, ‖f k-g k‖ ≤ δ) (out : ∀ k ∉ cube n, f k = g k) :
    (∑' k, m k*‖f k-g k‖) ≤ cubeCost n*δ := by
  rw [tsum_eq_sum (s := cube n) (fun k hk => by simp [out k hk]),cubeCost,Finset.sum_mul]
  exact Finset.sum_le_sum (fun k _ => mul_le_mul (mle k) (close k) (norm_nonneg _)
    ((nn k).trans (mle k)))

theorem cube_size_five_le {f g : Coeffs} {n : ℕ} {δ : ℝ}
    (close : ∀ k, ‖f k-g k‖ ≤ δ) (out : ∀ k ∉ cube n, f k = g k) :
    sizeAt 5 (f-g) ≤ cubeCost n*δ := by
  have h := cube_mass_le (fun k => length k^5) (fun k => pow_nonneg (norm_nonneg _) _) (fun k => by
    have h : 0 ≤ length k := norm_nonneg _
    linarith [inv_nonneg.mpr h]) close out
  have zero (k : Lattice) (hk : k ∉ cube n) : profile 5 (f-g) k = 0 := by
    simp [profile,out k hk]
  have eq : (∑' k, profile 5 (f-g) k) = ∑ k ∈ cube n, profile 5 (f-g) k := tsum_eq_sum zero
  change (∑' k, profile 5 (f-g) k) ≤ _ at h
  rw [eq] at h
  apply le_trans _ h
  unfold sizeAt totalSize
  rw [tsum_eq_sum (s := cube n) (fun k hk => by rw [zero k hk]; norm_num)]
  apply Real.sqrt_le_iff.mpr
  have nn (k : Lattice) : 0 ≤ profile 5 (f-g) k := mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
  exact ⟨Finset.sum_nonneg (fun k _ => nn k),Finset.sum_sq_le_sq_sum_of_nonneg (fun k _ => nn k)⟩

theorem cube_initial_bound (a v : State) {n : ℕ} {δ : ℝ}
    (close : ∀ k, ‖v.val k - truncate n a.val k‖ ≤ δ)
    (out : ∀ k ∉ cube n, v.val k = 0) :
    sizeAt 5 v.val ≤ sizeAt 5 a.val + cubeCost n*δ := by
  let g := truncate n a.val
  have zeros (k : Lattice) (hk : k ∉ cube n) : g k = 0 := by simp [g,truncate,hk]
  have reg : regular 5 g := summable_of_ne_finset_zero (s := cube n)
    (fun k hk => by simp [profile,zeros k hk])
  have le (k : Lattice) : profile 5 g k ^ 2 ≤ profile 5 a.val k ^ 2 := by
    by_cases h : k ∈ cube n <;> simp [g,truncate,profile,h,sq_nonneg]
  have scale : sizeAt 5 g ≤ sizeAt 5 a.val := Real.sqrt_le_sqrt (reg.tsum_le_tsum le a.property.2)
  let X := pack 5 v.val v.property.2
  let Y := pack 5 g reg
  have nx : ‖X‖ = sizeAt 5 v.val := weighted_norm X (fun _ => rfl)
  have ny : ‖Y‖ = sizeAt 5 g := weighted_norm Y (fun _ => rfl)
  have nd : ‖X-Y‖ = sizeAt 5 (v.val-g) := weighted_norm _ (fun k => by
    change length k^5 • v.val k - length k^5 • g k = length k^5 • (v.val k-g k)
    rw [smul_sub])
  have ec := cube_size_five_le close (fun k hk => (out k hk).trans (zeros k hk).symm)
  change sizeAt 5 (v.val-g) ≤ _ at ec
  linarith [norm_sub_norm_le X Y]

theorem rounded_tail {f v : Coeffs} {n : ℕ} {δ : ℝ} (m : Lattice → ℝ) (nn : ∀ k, 0 ≤ m k)
    (mle : ∀ k, m k ≤ 1+length k+length k^5+(length k)⁻¹)
    (sm : Summable (fun k => m k*‖f k‖))
    (close : ∀ k, ‖v k-truncate n f k‖ ≤ δ) (out : ∀ k ∉ cube n, v k = 0) :
    (∑' k, m k*‖v k-f k‖) ≤ cubeCost n*δ + ∑' k, m k*‖f k-truncate n f k‖ := by
  let b (k : Lattice) := m k*‖v k-truncate n f k‖
  let c (k : Lattice) := m k*‖f k-truncate n f k‖
  have sb : Summable b := summable_of_ne_finset_zero (s := cube n)
    (fun k hk => by simp [b,out k hk,truncate,hk])
  have sc : Summable c := Summable.of_nonneg_of_le (fun k => mul_nonneg (nn k) (norm_nonneg _))
    (fun k => by by_cases hk : k ∈ cube n <;> simp [c,truncate,hk,mul_nonneg (nn k) (norm_nonneg _)]) sm
  have row (k : Lattice) : m k*‖v k-f k‖ ≤ b k+c k := by
    dsimp [b,c]; rw [←mul_add,norm_sub_rev (f k)]
    exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub ..) (nn k)
  have sa := Summable.of_nonneg_of_le (fun k => mul_nonneg (nn k) (norm_nonneg _)) row (sb.add sc)
  have h := sa.tsum_le_tsum row (sb.add sc)
  rw [sb.tsum_add sc] at h
  exact h.trans (add_le_add (cube_mass_le m nn mle close (fun k hk => by simp [out k hk,truncate,hk])) le_rfl)

end
end Toromi.Lifetime
