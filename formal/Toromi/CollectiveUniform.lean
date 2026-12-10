import Toromi.CollectiveSigned

namespace Toromi.CollectiveTrial
open Sobolev PeriodicStability EndpointConversion FixedReceiver CollectiveShell SignedObservable SuccessorProcedure Finset Set MeasureTheory
open scoped InnerProductSpace
noncomputable section

private theorem self_mode (u : State) (i : Lattice) :
    ‖bilinear u.val u.val i‖ ≤ length i*(l2 u.val)^2/2 := by
  let y := bilinear u.val u.val i
  have perp : inner ℂ y (freq i) = 0 := by rw [←inner_conj_symm]; simp [y,bilinear,projected_transverse]
  have sq := NextReceiver.square_of_regular u.property.1 u.property.2
  have signed := NextReceiver.symmetric_sum i y perp sq sq
  have e : ‖y‖^2 = modeSum i y u.val u.val := by
    rw [←NextReceiver.projected_sum i y perp u.property.1 u.property.1 u.property.2 u.property.2]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) y).symm
  rw [←e,abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))] at signed
  by_cases zero : y = 0
  · change ‖y‖ ≤ _
    rw [zero,norm_zero]
    exact div_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _)) (by norm_num)
  · have y0 := norm_pos_iff.mpr zero
    have p : ‖y‖*‖y‖ ≤ ‖y‖*(length i*(l2 u.val)^2/2) := by linarith only [signed]
    exact (mul_le_mul_iff_right₀ y0).mp p

theorem shell_card : (annulus 4).card ≤ 3375 := by
  have sub : annulus 4 ⊆ cube 7 := by
    intro i hi
    apply (mem_cube i _).mpr
    have b := (radius_le i).trans_lt (mem_annulus.mp hi).2
    norm_num at b
    exact Nat.le_of_lt_succ (by exact_mod_cast b)
  exact (Finset.card_le_card sub).trans (by rw [card_cube]; norm_num)

/-- An independent refusal uniform over all fields with just the original energy
ceiling and the specified initially empty receiving shell on an attained prefix. -/
theorem uniform_refusal (a : State) {h : ℝ} (time : h ∈ Icc 0 step)
    (live : before (PeriodicIVP.flow.limit a) h) (energy : (l2 a.val)^2 ≤ 3/2)
    (empty : ∀ i ∈ annulus 4, a.val i = 0) :
    2*‖block (annulus 4) (PeriodicIVP.flow.value a h).val‖ < eta := by
  let u := PeriodicIVP.flow.value a
  have key (i : Lattice) (hi : i ∈ annulus 4) : ‖(u h).val i‖ ≤ 6*h := by
    have eq := OpeningWeight.duhamel PeriodicIVP.flow a i time.1 live
    rw [empty i hi,smul_zero,zero_add] at eq
    change ‖(PeriodicIVP.flow.value a h).val i‖ ≤ _
    rw [eq]
    have pt (s : ℝ) (hs : s ∈ Ioc 0 h) :
        ‖Real.exp (-(h-s)*length i^2) • bilinear (u s).val (u s).val i‖ ≤ (6:ℝ) := by
      have ht : before (PeriodicIVP.flow.limit a) s := fun m hm => hs.2.trans_lt (live m hm)
      have e := (pow_le_pow_left₀ (Real.sqrt_nonneg _) (FlowEnergy.nonincrease a hs.1.le ht) 2).trans energy
      have price := (self_mode (u s) i).trans (div_le_div_of_nonneg_right
        (mul_le_mul (mem_annulus.mp hi).2.le e (sq_nonneg _) (by norm_num)) (by norm_num))
      have ex := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hs.2)) (sq_nonneg (length i)))
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) ex).trans (price.trans (by norm_num))
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] using
      intervalIntegral.norm_integral_le_of_norm_le time.1 (Filter.Eventually.of_forall pt)
        (continuous_const.intervalIntegrable (μ := volume) 0 h)
  have ub : ‖block (annulus 4) (u h).val‖^2 ≤ 3375*(6*h)^2 := by
    rw [block_sq]
    apply (sum_le_sum (g := fun _ => (6*h)^2) (fun i hi => pow_le_pow_left₀ (norm_nonneg _) (key i hi) 2)).trans
    simp only [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast shell_card) (sq_nonneg _)
  have sz : ‖block (annulus 4) (u h).val‖ ≤ 354*h := by
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) time.1)
    exact ub.trans (by nlinarith only [sq_nonneg h])
  have win : h ≤ 1/262144 := time.2
  change 2*‖block (annulus 4) (u h).val‖ < 1/64
  linarith only [win,sz]

end
end Toromi.CollectiveTrial
