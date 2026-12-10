import Toromi.LifetimeSmoothingWeight

namespace Toromi.Lifetime.Smoothing
open Sobolev PeriodicStability SuccessorProcedure GlobalControl Real Set MeasureTheory
noncomputable section

private def kernel (x : ℝ) := x^(-(1/2):ℝ)

private theorem kernel_int (B T : ℝ) :
    IntervalIntegrable (fun s => B^2*kernel (T-s)) volume 0 T ∧
    (∫ s in (0:ℝ)..T, B^2*kernel (T-s)) = 2*B^2*sqrt T := by
  have h : IntervalIntegrable kernel volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < (-(1/2):ℝ))
  have hr : IntervalIntegrable (fun s => kernel (T-s)) volume 0 T := by
    simpa using (h.comp_sub_left T).symm
  refine ⟨hr.const_mul _,?_⟩
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_left]
  simp only [sub_self,sub_zero,kernel]
  rw [integral_rpow (Or.inl (by norm_num))]
  norm_num [Real.sqrt_eq_rpow]
  ring

private theorem heat_weight (n : ℕ) {s T : ℝ} (hs : s ≤ T) (k : Lattice) :
    weight n T k*exp (-(T-s)*length k^2) ≤ weight n s k*exp (-((T-s)/2)*length k^2) := by
  have l : 0 ≤ length k := norm_nonneg _
  have sq : length k ≤ length k^2 := by
    by_cases h : k = 0
    · simp [h,length,vector,EuclideanSpace.norm_eq,Fin.sum_univ_three]
    · nlinarith [mul_nonneg l (sub_nonneg.mpr (frequency_gap h))]
  have bd := (min_le_left (length k) (n:ℝ)).trans sq
  unfold weight
  rw [←exp_add,←exp_add]
  apply exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left bd (sub_nonneg.mpr hs)]

/-- On a prefix with bounded capped mass, one half of heat dissipation pays
the growing exponential weight. The remainder controls the advective derivative. -/
theorem spend (a : State) (n : ℕ) {T B : ℝ} (hT : 0 ≤ T) (live : before (PeriodicIVP.flow.limit a) T)
    (bound : ∀ s ∈ Icc 0 T, mass n s (PeriodicIVP.flow.value a s).val ≤ B) :
    mass n T (PeriodicIVP.flow.value a T).val ≤ wiener a.val + 2*B^2*sqrt T := by
  let u (t : ℝ) := (PeriodicIVP.flow.value a t).val
  let conv (k : Lattice) (s : ℝ) := exp (-(T-s)*length k^2) • bilinear (u s) (u s) k
  let g (k : Lattice) (s : ℝ) := weight n T k*‖conv k s‖
  have gc (k : Lattice) : ContinuousOn (g k) (Icc 0 T) := by
    have scalar : Continuous (fun s : ℝ => exp (-(T-s)*length k^2)) := by fun_prop
    exact continuousOn_const.mul ((scalar.continuousOn.smul (OpeningWeight.force_continuous PeriodicIVP.flow a k hT live)).norm)
  have per (k : Lattice) : weight n T k*‖u T k‖ ≤ ‖a.val k‖+∫ s in (0:ℝ)..T, g k s := by
    have raw := OpeningWeight.duhamel PeriodicIVP.flow a k hT live
    change u T k = _ + ∫ s in (0:ℝ)..T, conv k s at raw
    have b := (norm_add_le (exp (-T*length k^2) • a.val k) (∫ s in (0:ℝ)..T, conv k s)).trans
      (add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm hT))
    rw [← raw] at b
    have hw := heat_weight n (s := 0) hT k
    have small : exp (-(T/2)*length k^2) ≤ 1 := exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
    simp only [sub_zero,weight,zero_mul,zero_div,exp_zero,one_mul] at hw
    have free : weight n T k * exp (-T*length k^2) ≤ 1 := hw.trans small
    have paid := mul_le_mul_of_nonneg_left b (weight_pos n T k).le
    rw [norm_smul,Real.norm_of_nonneg (exp_pos _).le,mul_add,←mul_assoc,←intervalIntegral.integral_const_mul] at paid
    exact paid.trans (add_le_add (mul_le_of_le_one_left (norm_nonneg _) free) le_rfl)
  apply Real.tsum_le_of_sum_le (fun k => mul_nonneg (weight_pos ..).le (norm_nonneg _))
  intro S
  have total := Finset.sum_le_sum (s := S) (fun k _ => per k)
  rw [Finset.sum_add_distrib,← intervalIntegral.integral_finsetSum (fun k (_ : k ∈ S) => (gc k).intervalIntegrable_of_Icc hT)] at total
  have sm := (summable_masses a.property.1.1 (lower_order a.property.1.1 (by decide : 3≤5) a.property.2)).2.1
  apply total.trans (add_le_add (sm.sum_le_tsum S (fun _ _ => norm_nonneg _)) ?_)
  rw [← (kernel_int B T).2]
  apply intervalIntegral.integral_mono_on_of_le_Ioo hT
    ((continuousOn_finsetSum S (fun k _ => gc k)).intervalIntegrable_of_Icc hT) (kernel_int B T).1
  intro s hs
  let z := T-s
  have zp : 0 < z := sub_pos.mpr hs.2
  have pz : kernel z = 1/sqrt z := by rw [kernel,rpow_neg zp.le,←sqrt_eq_rpow,one_div]
  have gain (k : Lattice) : length k*exp (-(z/2)*length k^2) ≤ kernel z := by
    have h := SuccessorBudget.heat_gain (half_pos zp) (length k)
    rw [←neg_mul] at h
    apply h.trans
    rw [pz]
    apply one_div_le_one_div_of_le (sqrt_pos.mpr zp)
    nlinarith [sq_sqrt zp.le,sq_sqrt (half_pos zp).le,sqrt_nonneg z,sqrt_nonneg (z/2)]
  have reg := lower_order (PeriodicIVP.flow.value a s).property.1.1 (by decide : 0≤5) (PeriodicIVP.flow.value a s).property.2
  have one (k : Lattice) : g k s ≤ kernel z*(weight n s k*LocalH3.envelope (u s) (u s) k) := by
    let E := LocalH3.envelope (u s) (u s) k
    have nn : 0 ≤ E := tsum_nonneg (fun j => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have b := LocalH3.pointwise reg reg (PeriodicIVP.flow.value a s).property.1.2.2 k
    change ‖bilinear (u s) (u s) k‖ ≤ length k*E at b
    have w := heat_weight n hs.2.le k
    change weight n T k*exp (-z*length k^2) ≤ weight n s k*exp (-(z/2)*length k^2) at w
    change weight n T k*‖exp (-z*length k^2) • bilinear (u s) (u s) k‖ ≤ kernel z*(weight n s k*E)
    rw [norm_smul,Real.norm_of_nonneg (exp_pos _).le,←mul_assoc]
    calc _ ≤ (weight n s k*exp (-(z/2)*length k^2))*(length k*E) :=
              mul_le_mul w b (norm_nonneg _) (mul_nonneg (weight_pos ..).le (exp_pos _).le)
         _ = (length k*exp (-(z/2)*length k^2))*(weight n s k*E) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (gain k) (mul_nonneg (weight_pos ..).le nn)
  have h := (Finset.sum_le_sum (s := S) (fun k _ => one k)).trans_eq (Finset.mul_sum ..).symm
  have cap := (envelope_bound n hs.1.le (PeriodicIVP.flow.value a s) S).trans
    (pow_le_pow_left₀ (tsum_nonneg (fun k => mul_nonneg (weight_pos n s k).le (norm_nonneg _))) (bound s ⟨hs.1.le,hs.2.le⟩) 2)
  have kn : 0 ≤ kernel z := by rw [pz]; positivity
  exact h.trans ((mul_le_mul_of_nonneg_left cap kn).trans_eq (mul_comm ..))

end
end Toromi.Lifetime.Smoothing
