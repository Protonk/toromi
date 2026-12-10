import Toromi.NextWitness
import Toromi.GlobalControlComparison

namespace Toromi.GlobalControl
open Finset Sobolev PeriodicStability FixedReceiver CubicReference SuccessorProcedure Set
noncomputable section

/-- The weight at the origin is zero. The other keys use the Euclidean length. -/
def negativeRow (f : Coeffs) (k : Lattice) := (length k)⁻¹*‖f k‖

private theorem low_volume (n : ℕ) : (∑ k ∈ cube n, Sobolev.weight k) ≤ 26*n := by
  induction n with
  | zero => simp [cube,Sobolev.weight,radius]
  | succ n ih =>
    have sub : cube n ⊆ cube (n+1) := fun k hk => (mem_cube k _).2 (Nat.le_succ_of_le ((mem_cube k _).1 hk))
    have card : ((cube (n+1) \ cube n).card : ℝ) = 24*((n:ℝ)+1)^2+2 := by
      rw [card_sdiff_of_subset sub,Nat.cast_sub (Finset.card_le_card sub),card_cube,card_cube]
      push_cast; ring
    have d : 0 < (n:ℝ)+1 := by positivity
    have shell (k : Lattice) (hk : k ∈ cube (n+1) \ cube n) : weight k = 1/((n:ℝ)+1)^2 := by
      obtain ⟨a,b⟩ := mem_sdiff.mp hk
      rw [mem_cube] at a b
      have eq : radius k = n+1 := by omega
      simp only [weight,eq,Nat.cast_add_one]
    rw [←sum_sdiff sub,sum_congr rfl shell,sum_const,nsmul_eq_mul,card,Nat.cast_add_one]
    have p : (24*((n:ℝ)+1)^2+2)*(1/((n:ℝ)+1)^2) ≤ 26 := by
      field_simp
      nlinarith [sq_nonneg (n:ℝ),Nat.cast_nonneg (α := ℝ) n]
    linarith only [ih,p]

private theorem inv_le (k : Lattice) : ((length k)⁻¹)^2 ≤ weight k := by
  by_cases h : radius k = 0
  · obtain ⟨i,j,z⟩ := k
    simp [radius] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    simp [length,vector,weight,radius]
  have pos : (0:ℝ)<radius k := by exact_mod_cast Nat.pos_of_ne_zero h
  rw [inv_pow,←one_div,weight]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ pos.le (radius_le k) _)

theorem low_price (S : Finset Lattice) (sub : S ⊆ cube 64) (f : Coeffs)
    (reg : squareSummable f) : (∑ k ∈ S, negativeRow f k) ≤ 41*l2 f := by
  have h := (sum_le_sum (fun k (_ : k ∈ S) => inv_le k)).trans
    ((sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => by unfold weight; positivity)).trans (low_volume 64))
  have b : Real.sqrt (∑ k ∈ S, ((length k)⁻¹)^2) ≤ 41 := Real.sqrt_le_iff.mpr ⟨by norm_num,h.trans (by norm_num)⟩
  exact (Real.sum_mul_le_sqrt_mul_sqrt S (fun k => (length k)⁻¹) (fun k => ‖f k‖)).trans
    (mul_le_mul b (Real.sqrt_le_sqrt (reg.sum_le_tsum S (fun _ _ => sq_nonneg _))) (Real.sqrt_nonneg _) (by norm_num))

theorem tail_price (S : Finset Lattice) (outside : ∀ k ∈ S, k ∉ cube 64)
    (f : Coeffs) (summ : Summable (EndpointConversion.weighted f)) :
    (∑ k ∈ S, negativeRow f k) ≤ (∑' k, EndpointConversion.weighted f k)/2^65 := by
  apply le_trans _ (div_le_div_of_nonneg_right (summ.sum_le_tsum S (fun k _ => by unfold EndpointConversion.weighted; positivity)) (by positivity))
  rw [sum_div]
  apply sum_le_sum
  intro k hk
  have rad := outside k hk
  rw [mem_cube] at rad
  have big := (radius_le k).trans (EndpointConversion.euclidean_le_l1 k)
  have cut : (65:ℝ) ≤ radius k := by exact_mod_cast (by omega : 65 ≤ radius k)
  have nn : 65 ≤ EndpointConversion.l1Length k := by exact_mod_cast cut.trans big
  have len : 1 ≤ length k := (show (1:ℝ) ≤ radius k by exact_mod_cast (by omega : 1 ≤ radius k)).trans (radius_le k)
  apply (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ len) (norm_nonneg (f k))).trans
  rw [one_mul,le_div_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) nn) (norm_nonneg _)

theorem diff_low (a b c : Coeffs) (S : Finset Lattice) :
    (∑ k ∈ S, negativeRow (a-b) k) ≤
      (∑ k ∈ S, negativeRow (a-c) k)+(∑ k ∈ S, negativeRow (b-c) k) := by
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro k _
  simp only [negativeRow,Pi.sub_apply,←mul_add]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (norm_nonneg _))
  simpa only [sub_sub_sub_cancel_right] using norm_sub_le (a k-c k) (b k-c k)

private theorem regDiff (v : State) (t : ℝ) : squareSummable (v.val-ref t) := by
  have v0 := lower_order v.property.1.1 (by decide : 0 ≤ 5) v.property.2
  simpa only [regular,profile,pow_zero,one_mul,squareSummable] using SuccessorStrong.regular_sub v0 (reference_regular 0 t)

/-- The published clock and exponential mass buy an inverse-length Wiener
distance to the true time-shifted fluid, with arbitrary parity and no sign input. -/
theorem receipt (v : State) {b : ℝ} (clock : b ∈ Icc 0 endTime)
    (analytic : Summable (EndpointConversion.weighted v.val))
    (mass : (∑' k, EndpointConversion.weighted v.val k) ≤ 128)
    (tube : l2 (v.val-ref b) ≤ 391*b^4) :
    Summable (negativeRow (v.val-(DoubledShear.u b).val)) ∧
      (∑' k, negativeRow (v.val-(DoubledShear.u b).val) k) < 1/2^44 := by
  let u := DoubledShear.u b
  let w := v.val-u.val
  have old := CubicHandoff.realizes clock (le_refl 16)
  have all (S : Finset Lattice) : (∑ k ∈ S, negativeRow w k) ≤ 41*782/32000^4+144/2^65 := by
    let A := S ∩ cube 64
    let B := S \ cube 64
    have sub : A ⊆ cube 64 := inter_subset_right
    have dis (k : Lattice) (hk : k ∈ B) : k ∉ cube 64 := (mem_sdiff.mp hk).2
    have lo := (diff_low v.val u.val (ref b) A).trans
      (add_le_add (low_price A sub _ (regDiff v b)) (low_price A sub _ (regDiff u b)))
    have hi (k : Lattice) : negativeRow w k ≤ negativeRow v.val k + negativeRow u.val k := by
      simp only [negativeRow,w,Pi.sub_apply,←mul_add]
      exact mul_le_mul_of_nonneg_left (norm_sub_le ..) (inv_nonneg.mpr (norm_nonneg _))
    have high := (sum_le_sum (fun k (_ : k ∈ B) => hi k)).trans_eq (sum_add_distrib ..)
    have paid := high.trans (add_le_add (tail_price B dis _ analytic) (tail_price B dis _ old.summable))
    have time := pow_le_pow_left₀ clock.1 (clock.2.trans (end_small.trans (by norm_num : (1:ℝ)/32760 ≤ 1/32000))) 4
    change (∑ k ∈ A, negativeRow w k) ≤ _ at lo
    have split : (∑ k ∈ S, negativeRow w k) = (∑ k ∈ A, negativeRow w k)+(∑ k ∈ B, negativeRow w k) :=
      (sum_inter_add_sum_sdiff S (cube 64) _).symm
    rw [split]
    linarith only [lo,paid,old.close,tube,old.analytic,mass,time]
  have nn (k : Lattice) : 0 ≤ negativeRow w k := mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)
  exact ⟨summable_of_sum_le nn all,(Real.tsum_le_of_sum_le nn all).trans_lt numeric_budgets.2.2.1⟩

theorem witness_receipt (sign : Bool) :
    (∑' k, negativeRow ((NextWitness.state sign).val-(DoubledShear.u SuccessorBudget.tau).val) k) < 1/2^44 := by
  have p := NextWitness.receives sign
  exact (receipt _ (by norm_num [endTime,SuccessorBudget.tau,SuccessorBudget.duration]) p.summable
    (p.analytic.trans (by norm_num)) p.close).2

end
end Toromi.GlobalControl
