import Toromi.GlobalControlBudget

namespace Toromi.GlobalControl
open Sobolev PeriodicStability SuccessorProcedure SameSolution Set Real
noncomputable section

/-- Remove d homogeneous derivatives from an H³ Hilbert state. The mean-zero
field has zero at the origin, where the inverse multiplier is totalized. -/
def lowerOperator (d : ℕ) : Hilbert →L[ℝ] Hilbert :=
  lp.mapCLM 2 (fun k => (length k^d)⁻¹ • ContinuousLinearMap.id ℝ CVec) zero_le_one (fun k => by
    apply (norm_smul_le ..).trans
    apply mul_le_one₀ _ (norm_nonneg _) ContinuousLinearMap.norm_id_le
    have pos : 0≤length k := norm_nonneg _
    rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg pos d))]
    by_cases hk : k=0
    · cases d <;> simp [hk,length,vector,EuclideanSpace.norm_eq,Fin.sum_univ_three]
    · exact inv_le_one_of_one_le₀ (one_le_pow₀ (frequency_gap hk)))

theorem lower_operator_norm (v : State) {s : ℕ} (h : s≤3) :
    ‖lowerOperator (3-s) (hilbert3 v)‖ = sizeAt s v.val := by
  apply weighted_norm
  intro k
  change (length k ^ (3-s))⁻¹ • (length k ^ 3 • v.val k) = length k ^ s • v.val k
  by_cases hk : k=0
  · simp [hk,v.property.1.1]
  have nz : length k ≠ 0 := (zero_lt_one.trans_le (frequency_gap hk)).ne'
  rw [smul_smul,show length k^3 = length k^(3-s)*length k^s by rw [←pow_add,Nat.sub_add_cancel h]]
  congr 1
  field_simp

theorem sobolev_path (M : MaximalIVP) (v : State) {n : ℕ} (order : n≤3) {t : ℝ}
    (t0 : 0≤t) (live : before (M.limit v) t) :
    ContinuousOn (fun s => sizeAt n (M.value v s).val) (Icc 0 t) := by
  have h := ((lowerOperator (3-n)).continuous.comp_continuousOn (M.continuous3 v t t0 live)).norm
  apply h.congr
  intro r _
  exact (lower_operator_norm _ order).symm

private theorem poincare12 (v : State) : sizeAt 1 v.val^2 ≤ sizeAt 2 v.val^2 := by
  have reg (n : ℕ) (h : n≤5) := lower_order v.property.1.1 h v.property.2
  simp only [sizeAt,totalSize,Real.sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _))]
  apply (reg 1 (by decide)).tsum_le_tsum _ (reg 2 (by decide))
  intro k
  by_cases hk : k=0
  · simp [hk,v.property.1.1,profile]
  have power : length k^1 ≤ length k^2 := pow_le_pow_right₀ (frequency_gap hk) (by decide)
  exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right power (norm_nonneg _)) 2

/-- The precise remaining differential premise for the strain argument,
on the actual velocity at attained times of its own maximal lifespan. -/
def StrainEstimate : Prop :=
  ∀ s, 0≤s → before (PeriodicIVP.flow.limit original) s → ∃ d,
    HasDerivWithinAt (fun r => sizeAt 1 (DoubledShear.u r).val^2) d (Ici s) s ∧
      d ≤ -2*(1-sqrt ((∑' k, inverseFourth k)/27)*sizeAt 1 (DoubledShear.u s).val)*
        sizeAt 2 (DoubledShear.u s).val^2

/-- This conditional original-flow theorem consumes precisely the strain
differential estimate. The full dissipation, symmetry, Wiener budget,
continuation, clock, and exponential enstrophy conclusions are discharged. -/
theorem original_of_strain (hyp : StrainEstimate) :
    PeriodicIVP.flow.limit original = none ∧
    ∀ t, 0 ≤ t → sizeAt 1 (DoubledShear.u t).val^2 ≤ 3*exp (-t/100) ∧
      (∫ s in 0..t, wiener (DoubledShear.u s).val^2) < 90 := by
  let c := sqrt ((∑' k, inverseFourth k)/27)
  let E (t : ℝ) := sizeAt 1 (DoubledShear.u t).val^2
  let R (t : ℝ) := sizeAt 2 (DoubledShear.u t).val^2
  let W (t : ℝ) := wiener (DoubledShear.u t).val^2
  have nn : 0 ≤ ∑' k, inverseFourth k := tsum_nonneg (fun _ => by unfold inverseFourth; positivity)
  have csq : c^2 = (∑' k, inverseFourth k)/27 := sq_sqrt (by positivity)
  have gap : c*sqrt 3 < 199/200 := by
    have sq := calc (c*sqrt 3)^2 = (∑' k, inverseFourth k)/9 := by
                      rw [mul_pow,csq,sq_sqrt (by norm_num : (0:ℝ)≤3)]; ring
                    _ < (199/200)^2 := by linarith only [lattice_sum,numeric_budgets.1]
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) sq
  have e0 : E 0 = 3 := by simpa only [E,DoubledShear.u,PeriodicIVP.flow.initial] using FlowEnergy.original_sizes.2
  have all (t : ℝ) (ht : 0≤t) (live : before (PeriodicIVP.flow.limit original) t) :
      E t ≤ 3*exp (-t/100) ∧ (∫ s in 0..t, W s) < 90 := by
    have ce : ContinuousOn E (Icc 0 t) := (sobolev_path _ original (by decide : 1≤3) ht live).pow 2
    have cr : ContinuousOn R (Icc 0 t) := (sobolev_path _ original (by decide : 2≤3) ht live).pow 2
    have ez (s : ℝ) (hs : s ∈ Icc 0 t) : 0 ≤ E s := sq_nonneg _
    have hpc (s : ℝ) (hs : s ∈ Ico 0 t) : E s ≤ R s := poincare12 _
    have each (s : ℝ) (hs : s ∈ Ico 0 t) := hyp s hs.1 (fun m hm => hs.2.trans (live m hm))
    choose d der law using each
    let D (s : ℝ) := if h : s ∈ Ico 0 t then d s h else 0
    have ed (s : ℝ) (hs : s ∈ Ico 0 t) : HasDerivWithinAt E (D s) (Ici s) s := by
      simpa only [E,D,dif_pos hs] using der s hs
    have el (s : ℝ) (hs : s ∈ Ico 0 t) : D s ≤ -2*(1-c*sqrt (E s))*R s := by
      have nn : 0≤sizeAt 1 (DoubledShear.u s).val := sqrt_nonneg _
      simpa only [E,R,c,D,dif_pos hs,sqrt_sq nn] using law s hs
    refine ⟨enstrophy_decay ht (sqrt_nonneg _) gap ce e0.le ed el hpc,?_⟩
    have rh := integrated_enstrophy ht (sqrt_nonneg _) gap ce e0.le ez cr ed el hpc
    have pay := FlowEnergy.original_dissipation ht live
    change (∫ s in 0..t,E s) ≤ _ at pay
    have cw : ContinuousOn W (Icc 0 t) := by
      apply ((OpeningWeight.capped_path PeriodicIVP.flow original 0 ht live).pow 2).congr
      intro r _
      simp only [OpeningWeight.amount,OpeningWeight.weightedRow,OpeningWeight.cap,Nat.min_zero,
        pow_zero,one_mul,Pi.pow_apply,W,wiener,DoubledShear.u]
    have rhs : ContinuousOn (fun s => 5*(R s+4*E s)) (Icc 0 t) := (cr.add (ce.const_mul 4)).const_mul 5
    have upper := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht (cw.intervalIntegrable_of_Icc ht)
      (rhs.intervalIntegrable_of_Icc ht) (fun s hs => shifted_wiener (DoubledShear.u s).property.1.1
        (HalfPeriod.original hs.1 (fun m hm => hs.2.trans_lt (live m hm)))
        (lower_order (DoubledShear.u s).property.1.1 (by decide) (DoubledShear.u s).property.2))
    change (∫ s in 0..t,W s) ≤ ∫ s in 0..t,5*(R s+4*E s) at upper
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (cr.intervalIntegrable_of_Icc ht)
      ((ce.const_mul 4).intervalIntegrable_of_Icc ht),intervalIntegral.integral_const_mul] at upper
    linarith only [upper,rh,pay]
  have global := global_of_wiener original (fun t ht live => (all t ht live).2.le)
  refine ⟨global,fun t ht => all t ht ?_⟩
  simp [before,global]

end
end Toromi.GlobalControl
