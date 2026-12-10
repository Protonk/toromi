import Toromi.GlobalControlBox
import Toromi.EndpointConversion

namespace Toromi.GlobalControl
open Finset Sobolev
noncomputable section

def inverseFourth (k : Lattice) : ℝ := 1 / (normSq k : ℝ)^2
def shiftedFourth (k : Lattice) : ℝ := 1 / ((normSq k : ℝ)^2 + 4*normSq k)

theorem length_sq (k : Lattice) : length (evenKey k)^2 = (normSq k : ℝ) := by
  rw [EndpointConversion.frequency_sq]
  simp [normSq,evenKey,EndpointConversion.wave,Wave.sq]
  ring

private theorem mem_axis (x : ℤ) (n : ℕ) : x ∈ axis n ↔ x.natAbs ≤ n := by
  rw [axis,Finset.mem_Icc]
  cases x <;> simp
  omega

theorem mem_box (k : Lattice) (n : ℕ) : k ∈ box n ↔ radius (evenKey k) ≤ n := by
  simp only [box,mem_product,mem_axis,Sobolev.radius,evenKey,Int.natAbs_mul,max_le_iff]
  change _ ↔ _ ∧ _ ∧ 2*k.2.2.natAbs ≤ n
  omega

private theorem nested (n : ℕ) : box n ⊆ box (n+1) :=
  fun k h => (mem_box k _).2 ((mem_box k _).1 h |>.trans (Nat.le_succ n))

private theorem axis_card (n : ℕ) : (axis n).card = 2*n+1 := by
  simp only [axis, Int.card_Icc]
  omega

theorem box_card (n : ℕ) : (box n).card = (2*n+1)^2*(2*(n/2)+1) := by
  simp only [box,card_product,axis_card]
  ring

/-- With outer radius n+1, even faces include two new z slices.
Odd faces add only the horizontal rim of each old slice. -/
theorem shell_card (n : ℕ) : ((box (n+1) \ box n).card : ℝ) =
    if n % 2 = 0 then 8*((n:ℝ)+1)^2 else 16*((n:ℝ)+1)^2+2 := by
  rw [card_sdiff_of_subset (nested _),Nat.cast_sub (card_le_card (nested _)),box_card,box_card]
  by_cases hn : n%2=0
  · rw [if_pos hn, show (n+1)/2=n/2 by omega]
    generalize h : n/2 = m at *
    rw [show n = 2*m by omega]
    push_cast
    ring
  · rw [if_neg hn, show (n+1)/2=n/2+1 by omega]
    generalize h : n/2 = m at *
    rw [show n = 2*m+1 by omega]
    push_cast
    ring

private theorem row_price (q : ℕ) : 1 / (q : ℝ)^2 ≤ (rounded q : ℝ) / denominator := by
  by_cases h : q = 0
  · simp [h,rounded]
  have pos : 0 < q^2 := pow_pos (Nat.pos_of_ne_zero h) 2
  have div := Nat.lt_mul_div_succ (denominator-1) pos
  have bound : denominator ≤ ((denominator-1)/(q^2)+1)*q^2 := by
    rw [Nat.mul_comm]
    exact (by simpa [denominator] using div : 10^10 - 1 < q^2 * ((denominator-1)/q^2+1))
  rw [rounded,if_neg h]
  have norm : (denominator : ℝ) ≤ (((denominator-1)/q^2+1 : ℕ) : ℝ)*(q:ℝ)^2 := by exact_mod_cast bound
  apply (div_le_div_iff₀ (by positivity) (by norm_num [denominator])).2
  simpa only [one_mul] using norm

private theorem base_bound : (∑ k ∈ box 48, inverseFourth k) ≤ 85034866276/10^10 := by
  have h : (∑ k ∈ box 48, rounded (normSq k)) = 85034866276 := by
    simpa only [box,sum_product] using box48
  calc _ ≤ ∑ k ∈ box 48, (rounded (normSq k) : ℝ) / denominator := sum_le_sum (fun k _ => row_price _)
       _ = _ := by rw [←sum_div,←Nat.cast_sum,h]; norm_num [denominator]

private theorem next_bound (n : ℕ) (hn : 48 ≤ n) :
    (∑ k ∈ box (n+1), inverseFourth k) ≤ (∑ k ∈ box n, inverseFourth k)+17/((n:ℝ)+1)^2 := by
  have den : 0 < (n:ℝ)+1 := by positivity
  have bound (k : Lattice) (hk : k ∈ box (n+1) \ box n) :
      inverseFourth k ≤ 1/((n:ℝ)+1)^4 := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hk
    rw [mem_box] at h1 h2
    have r : radius (evenKey k) = n+1 := by omega
    have le := radius_le (evenKey k)
    rw [r,Nat.cast_add_one] at le
    rw [inverseFourth, ←length_sq, ←pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ den.le le 4)
  have card : ((box (n+1) \ box n).card : ℝ) ≤ 17*((n:ℝ)+1)^2 := by
    rw [shell_card]
    have nn : (48:ℝ) ≤ n := by exact_mod_cast hn
    split <;> nlinarith [sq_nonneg (n:ℝ)]
  rw [←sum_sdiff (nested n), add_comm]
  apply add_le_add le_rfl
  apply (sum_le_sum bound).trans
  rw [sum_const,nsmul_eq_mul]
  calc _ ≤ 17*((n:ℝ)+1)^2*(1/((n:ℝ)+1)^4) := mul_le_mul_of_nonneg_right card (by positivity)
       _ = _ := by field_simp

private theorem through_box (n : ℕ) (hn : 48 ≤ n) :
    (∑ k ∈ box n, inverseFourth k) ≤ 85034866276/10^10 + 17/48 - 17/(n:ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simpa only [Nat.cast_ofNat,add_sub_cancel_right] using base_bound
  | succ n hn ih =>
    apply (next_bound n hn).trans
    apply (add_le_add ih le_rfl).trans
    push_cast
    have npos : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    have spos : 0 < (n:ℝ)+1 := by positivity
    have tel : 17/((n:ℝ)+1)^2 ≤ 17/n-17/(n+1) := by
      field_simp
      nlinarith only [npos,sq_nonneg (n:ℝ)]
    linarith only [tel]

private theorem fourth_finite (S : Finset Lattice) :
    (∑ k ∈ S, inverseFourth k) ≤ 85034866276/10^10 + 17/48 := by
  let n := max 48 (S.sup (fun k => radius (evenKey k)))
  have sub : S ⊆ box n := fun k hk => (mem_box k n).2 ((le_sup (f := fun k => radius (evenKey k)) hk).trans (le_max_right ..))
  exact (sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => by unfold inverseFourth; positivity)).trans
    ((through_box n (le_max_left ..)).trans (sub_le_self _ (by positivity)))

theorem fourth_summable : Summable inverseFourth := summable_of_sum_le (fun _ => by unfold inverseFourth; positivity) fourth_finite

theorem lattice_sum : (∑' k, inverseFourth k) < 89/10 := by
  exact (Real.tsum_le_of_sum_le (fun _ => by unfold inverseFourth; positivity) fourth_finite).trans_lt (by norm_num)

private def rebate (k : Lattice) : ℚ :=
  match normSq k with
  | 1 => 4/5 | 2 => 1/6 | 4 => 1/32 | _ => 0

private theorem rebate_cost (k : Lattice) : shiftedFourth k + (rebate k : ℝ) ≤ inverseFourth k := by
  simp only [shiftedFourth, inverseFourth, rebate]
  split <;> rename_i h
  · rw [h]; norm_num
  · rw [h]; norm_num
  · rw [h]; norm_num
  · push_cast
    by_cases z : normSq k = 0
    · simp [z]
    have q : 0 < (normSq k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero z
    rw [add_zero]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith

theorem shifted_sum : (∑' k, shiftedFourth k) < 5 := by
  let s := box 2
  let d (k : Lattice) : ℝ := if k ∈ s then (rebate k : ℝ) else 0
  have cost (k : Lattice) : shiftedFourth k + d k ≤ inverseFourth k := by
    by_cases hk : k ∈ s
    · simpa [d,hk] using rebate_cost k
    · have r : 0 ≤ (rebate k : ℝ) := by unfold rebate; split <;> norm_num
      simpa [d,hk] using ((le_add_of_nonneg_right r).trans (rebate_cost k))
  have ds : Summable d := summable_of_ne_finset_zero (s := s) (fun k hk => by simp [d,hk])
  have d0 (k : Lattice) : 0 ≤ d k := by
    by_cases hk : k ∈ s
    · simp only [d,if_pos hk]
      unfold rebate
      split <;> norm_num
    · simp [d,hk]
  have shifted : Summable shiftedFourth := Summable.of_nonneg_of_le
    (fun k => by unfold shiftedFourth; positivity) (fun k => (le_add_of_nonneg_right (d0 k)).trans (cost k)) fourth_summable
  have discount : ∑' k, d k = 16/5 + 2/3 + 3/16 := by
    rw [tsum_eq_sum (s := s) (fun k hk => by simp [d,hk])]
    simp only [d,Finset.sum_ite_mem,s,Finset.inter_self]
    have v : (∑ k ∈ box 2, rebate k) = 16/5+2/3+3/16 := by decide +kernel
    rw [←Rat.cast_sum,v]; norm_num
  have h := (shifted.add ds).tsum_le_tsum cost fourth_summable
  rw [shifted.tsum_add ds,discount] at h
  linarith only [h,lattice_sum]

end
end Toromi.GlobalControl
