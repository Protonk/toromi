import Toromi.LifetimeComparisonLaw

namespace Toromi.Lifetime.Smoothing
open Sobolev PeriodicStability SuccessorProcedure GlobalControl Real Set
noncomputable section

def weight (n : ℕ) (t : ℝ) (k : Lattice) := exp (t * min (length k) n / 2)

def mass (n : ℕ) (t : ℝ) (f : Coeffs) := ∑' k, weight n t k*‖f k‖

theorem weight_pos (n : ℕ) (t : ℝ) (k : Lattice) : 0 < weight n t k := exp_pos _

theorem weight_const_bound (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (k : Lattice) :
    weight n t k ≤ exp (t*n/2) := by
  apply exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left (min_le_right (length k) (n:ℝ)) ht]

theorem mass_summable (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (v : State) :
    Summable (fun k => weight n t k*‖v.val k‖) := by
  have sm := (summable_masses v.property.1.1 (lower_order v.property.1.1 (by decide : 3≤5) v.property.2)).2.1
  exact Summable.of_nonneg_of_le (fun k => mul_nonneg (weight_pos ..).le (norm_nonneg _))
    (fun k => mul_le_mul_of_nonneg_right (weight_const_bound n ht k) (norm_nonneg _))
    (sm.mul_left (exp (t*n/2)))

theorem mass_zero (n : ℕ) (v : State) : mass n 0 v.val = wiener v.val := by
  simp [mass,weight,wiener]

theorem mass_cont (a : State) (n : ℕ) {T : ℝ} (hT : 0 ≤ T) (life : before (PeriodicIVP.flow.limit a) T) :
    ContinuousOn (fun t => mass n t (PeriodicIVP.flow.value a t).val) (Icc 0 T) := by
  let u := PeriodicIVP.flow.value a
  let W (t : ℝ) := exp (t*n/2)
  let δ (t : ℝ) (k : Lattice) := (weight n t k-W t)*‖(u t).val k‖
  have eq (t : ℝ) (ht : t ∈ Icc 0 T) : mass n t (u t).val =
      W t*wiener (u t).val + ∑ k ∈ cube n, δ t k := by
    have sm := (summable_masses (u t).property.1.1
      (lower_order (u t).property.1.1 (by decide : 3≤5) (u t).property.2)).2.1
    have diff : (∑' k, δ t k) = mass n t (u t).val-W t*wiener (u t).val := by
      simp only [δ,mass,wiener,sub_mul,←tsum_mul_left,←(mass_summable n ht.1 (u t)).tsum_sub (sm.mul_left (W t))]
    rw [tsum_eq_sum (s := cube n) (fun k hk => ?_)] at diff
    · linarith
    · have hn : n < radius k := lt_of_not_ge (fun h => hk ((mem_cube k n).mpr h))
      have hle : (n:ℝ) ≤ length k := (show (n:ℝ) ≤ radius k by exact_mod_cast hn.le).trans (radius_le k)
      simp [δ,weight,W,min_eq_right hle]
  have cu := PeriodicIVP.flow.continuous3 a T hT life
  have cW : Continuous W := by dsimp [W]; fun_prop
  have c0 := (path_masses cu (fun t _ => (u t).property.1.1) (fun _ _ _ => rfl)).2.1
  have cδ (k : Lattice) : ContinuousOn (fun t => δ t k) (Icc 0 T) := by
    have ck : Continuous (fun t => weight n t k) := by unfold weight; fun_prop
    exact ((ck.sub cW).continuousOn).mul (coefficient_path _ cu k).norm
  exact ((cW.continuousOn.mul c0).add (continuousOn_finsetSum _ (fun k _ => cδ k))).congr eq

theorem submultiplicative (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (p q : Lattice) :
    weight n t (p+q) ≤ weight n t p * weight n t q := by
  have add : vector (p+q) = vector p+vector q := by ext j; fin_cases j <;> simp [vector]
  have tri : length (p+q) ≤ length p+length q := by simpa only [length,add] using norm_add_le (vector p) (vector q)
  have pn : 0 ≤ length p := norm_nonneg _
  have qn : 0 ≤ length q := norm_nonneg _
  have nn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have cut : min (length (p+q)) n ≤ min (length p) n + min (length q) n := by
    rcases le_total (length p) (n:ℝ) with hp|hp <;> rcases le_total (length q) (n:ℝ) with hq|hq <;>
      simp only [min_eq_left hp,min_eq_right hp,min_eq_left hq,min_eq_right hq] <;>
      linarith [min_le_left (length (p+q)) (n:ℝ),min_le_right (length (p+q)) (n:ℝ)]
  unfold weight
  rw [←exp_add]
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left cut ht]

theorem envelope_bound (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (v : State) (S : Finset Lattice) :
    ∑ k ∈ S, weight n t k*LocalH3.envelope v.val v.val k ≤ mass n t v.val^2 := by
  let w (k : Lattice) := weight n t k • v.val k
  have norm (k : Lattice) : ‖w k‖ = weight n t k*‖v.val k‖ := by
    rw [show w k = weight n t k • v.val k from rfl,norm_smul,Real.norm_of_nonneg (weight_pos ..).le]
  have sm : Summable (fun k => ‖w k‖) := by simpa only [norm] using mass_summable n ht v
  have cap0 : OpeningWeight.weightedRow 0 w = fun k => ‖w k‖ := by
    funext k; simp [OpeningWeight.weightedRow,OpeningWeight.cap]
  have h := OpeningWeight.envelope_patch 0 w (cap0.symm ▸ sm) S
  simp only [OpeningWeight.cap,Nat.min_zero,pow_zero,one_mul,OpeningWeight.amount,OpeningWeight.weightedRow,norm] at h
  apply le_trans _ h
  apply Finset.sum_le_sum
  intro k _
  have cs' : Summable (fun j => ‖w j‖*‖w (k-j)‖) := by
    apply Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) _ (sm.mul_right (∑' l, ‖w l‖))
    intro j
    exact mul_le_mul_of_nonneg_left (sm.le_tsum (k-j) (fun _ _ => norm_nonneg _)) (norm_nonneg _)
  have row (j : Lattice) : weight n t k*(‖v.val j‖*‖v.val (k-j)‖) ≤ ‖w j‖*‖w (k-j)‖ := by
    have b := submultiplicative n ht j (k-j)
    rw [add_sub_cancel] at b
    rw [norm,norm]
    nlinarith only [mul_le_mul_of_nonneg_right b (mul_nonneg (norm_nonneg (v.val j)) (norm_nonneg (v.val (k-j))))]
  unfold LocalH3.envelope
  rw [←tsum_mul_left]
  exact (Summable.of_nonneg_of_le (fun j => mul_nonneg (weight_pos ..).le (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    row cs').tsum_le_tsum row cs'

end
end Toromi.Lifetime.Smoothing
