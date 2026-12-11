import Toromi.EndpointConversion

namespace Toromi.Lifetime.LatticeBound
open Finset Sobolev

def precision : ℕ := 10^10

private def majorant (a b c : ℕ) : ℕ :=
  let d := (a*a+b*b+c*c)^2
  if d=0 then 0 else precision / d + 1

/-- Count both signs of every positive coordinate, and count zero once. -/
private def both (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  f 0 + 2 * loop n 0
where
  loop : ℕ → ℕ → ℕ
  | 0, acc => acc
  | m+1, acc => loop m (acc + f (m+1))

private theorem loop_eq (f : ℕ → ℕ) (n acc : ℕ) :
    both.loop f n acc = acc + ∑ i ∈ range n, f (i+1) := by
  induction n generalizing acc with
  | zero => simp [both.loop]
  | succ n ih => rw [both.loop, ih, sum_range_succ]; omega

private theorem signed_sum (n : ℕ) (f : ℕ → ℕ) :
    ∑ z ∈ Icc (-(n:ℤ)) n, f z.natAbs = both n f := by
  induction n with
  | zero => simp [both, both.loop]
  | succ n ih =>
    have split : Icc (-((n+1:ℕ):ℤ)) ((n+1:ℕ):ℤ) =
        insert (-((n+1:ℕ):ℤ)) (insert ((n+1:ℕ):ℤ) (Icc (-(n:ℤ)) n)) := by
      ext x
      simp only [mem_Icc, mem_insert, Nat.cast_add, Nat.cast_one]
      omega
    have l : -((n+1:ℕ):ℤ) ∉ insert ((n+1:ℕ):ℤ) (Icc (-(n:ℤ)) n) := by
      simp only [mem_insert, mem_Icc, Nat.cast_add, Nat.cast_one]; omega
    have r : ((n+1:ℕ):ℤ) ∉ Icc (-(n:ℤ)) n := by
      simp only [mem_Icc, Nat.cast_add, Nat.cast_one]; omega
    rw [split, sum_insert l, sum_insert r, ih]
    simp only [Int.natAbs_neg, Int.natAbs_natCast, both, loop_eq, sum_range_succ]
    omega

/-- The finite cube certificate uses an integer number of ticks, each worth 10⁻¹⁰. -/
def cubeTicks (n : ℕ) : ℕ := both n (fun a => both n (fun b => both n (majorant a b)))

private theorem cubeTicks_eq (n : ℕ) :
    cubeTicks n = ∑ k ∈ cube n, majorant k.1.natAbs k.2.1.natAbs k.2.2.natAbs := by
  simp only [cubeTicks, ← signed_sum, cube, sum_product]

private theorem rowTicks (k : Lattice) :
    (1 / length k ^ 4 : ℝ) ≤ majorant k.1.natAbs k.2.1.natAbs k.2.2.natAbs / (precision:ℝ) := by
  let a := k.1.natAbs
  let b := k.2.1.natAbs
  let c := k.2.2.natAbs
  let d := (a*a+b*b+c*c)^2
  have hsq : length k ^ 2 = (a*a+b*b+c*c : ℕ) := by
    rw [EndpointConversion.frequency_sq]
    simp [a,b,c,EndpointConversion.wave,Wave.sq, ← sq, sq_abs]
  have hd : length k ^ 4 = (d:ℝ) := by
    rw [show 4=2*2 by decide, pow_mul, hsq]; norm_cast
  rw [hd]
  change 1/(d:ℝ) ≤ ((if d=0 then 0 else precision/d+1 : ℕ):ℝ) / precision
  by_cases hz : d=0
  · simp [hz]
  simp only [if_neg hz]
  apply (div_le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hz)
    (by norm_num [precision])).2
  rw [one_mul]
  exact_mod_cast (Nat.le_of_lt (Nat.lt_mul_div_succ precision (Nat.pos_of_ne_zero hz))).trans_eq
    (Nat.mul_comm ..)

private noncomputable def row (k : Lattice) : ℝ := 1 / length k ^ 4

private theorem shell_le (m : ℕ) (hm : 0 < m) :
    (∑ k ∈ cube (m+1), row k) ≤ (∑ k ∈ cube m, row k) + 26/(m:ℝ) - 26/((m:ℝ)+1) := by
  have sub : cube m ⊆ cube (m+1) := fun k hk =>
    (mem_cube k _).2 (((mem_cube k _).1 hk).trans (Nat.le_succ m))
  have size : ((cube (m+1) \ cube m).card : ℝ) = 24*((m:ℝ)+1)^2+2 := by
    rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub), card_cube, card_cube]
    push_cast
    ring
  have hr (k : Lattice) (hk : k ∈ cube (m+1) \ cube m) : row k ≤ 1/((m:ℝ)+1)^4 := by
    obtain ⟨hin,hout⟩ := mem_sdiff.mp hk
    rw [mem_cube] at hin hout
    have eq : radius k = m+1 := by omega
    have lower := radius_le k
    rw [eq, Nat.cast_add, Nat.cast_one] at lower
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) lower 4)
  have upper := sum_le_sum hr
  rw [sum_const, nsmul_eq_mul, size] at upper
  have pos : (0:ℝ)<m := by exact_mod_cast hm
  have one : (1:ℝ) ≤ m := by exact_mod_cast hm
  have step : (24*((m:ℝ)+1)^2+2)*(1/((m:ℝ)+1)^4) ≤ 26/(m:ℝ)-26/((m:ℝ)+1) := by
    have pos' : 0 < (m:ℝ)+1 := by positivity
    field_simp
    nlinarith [sq_nonneg (m:ℝ),pow_nonneg pos.le 3,pow_nonneg pos.le 4]
  rw [← sum_sdiff sub]
  linarith

/-- Reduce an infinite signed lattice estimate to a finite integer calculation. -/
theorem finite_sum_of_ticks (n : ℕ) (hn : 0 < n) (S : Finset Lattice) :
    ∑ k ∈ S, 1 / length k ^ 4 ≤ (cubeTicks n : ℝ) / precision + 26 / (n : ℝ) := by
  have initial : ∑ k ∈ cube n, row k ≤ (cubeTicks n : ℝ) / precision := by
    rw [cubeTicks_eq, Nat.cast_sum, Finset.sum_div]
    exact sum_le_sum fun k _ => rowTicks k
  have tail (m : ℕ) (hm : n ≤ m) :
      ∑ k ∈ cube m, row k ≤ (cubeTicks n : ℝ) / precision + 26/(n:ℝ) - 26/(m:ℝ) := by
    induction m, hm using Nat.le_induction with
    | base => linarith
    | succ m hm ih =>
      have shell := shell_le m (hn.trans_le hm)
      push_cast
      linarith
  let m := max n (S.sup radius)
  have sub : S ⊆ cube m := fun k hk => (mem_cube ..).2 ((Finset.le_sup hk).trans (le_max_right ..))
  exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
    ((tail m (le_max_left ..)).trans (sub_le_self _ (by positivity)))

private theorem core_certified : cubeTicks 60 < 163600000000 := by decide +kernel

/-- Upper bound for every finite set of signed Fourier frequencies. -/
theorem finite_sum (S : Finset Lattice) : ∑ k ∈ S, 1 / length k ^ 4 ≤ 2519/150 := by
  have h := finite_sum_of_ticks 60 (by decide) S
  have hc : (cubeTicks 60 : ℝ) < 163600000000 := by exact_mod_cast core_certified
  change _ ≤ (cubeTicks 60 : ℝ) / 10000000000 + 26/60 at h
  linarith

theorem summable_inverse_fourth : Summable (fun k : Lattice => 1 / length k ^ 4) :=
  summable_of_sum_le (fun _ => by positivity) finite_sum

/-- The infinite Euclidean fourth inverse moment of the nonzero signed lattice. -/
theorem lattice_sum : (∑' k : Lattice, 1 / length k ^ 4) ≤ 2519/150 := by
  exact Real.tsum_le_of_sum_le (fun _ => by positivity) finite_sum

end Toromi.Lifetime.LatticeBound
