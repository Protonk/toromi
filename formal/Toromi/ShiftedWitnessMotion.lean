import Toromi.ShiftedWitnessCosts

namespace Toromi.NextWitness.Shifted
open Sobolev PeriodicStability CubicReference FixedReceiver PeriodicL2 SuccessorProcedure SuccessorBudget Set
noncomputable section

theorem clock {s : ℝ} (hs : s ∈ Icc 0 duration) : tau+s ∈ Icc tau endTime :=
  ⟨by linarith only [hs.1],by unfold endTime; linarith only [hs.2]⟩

private theorem alive (b : Bool) {s : ℝ} (upto : s ≤ duration) :
    before (PeriodicIVP.flow.limit (state b)) s := by
  have life := (CubicHandoff.advance (receives b) (h := duration) (by norm_num [tau]) (by norm_num)
    (by norm_num [duration,tau]) le_rfl (by norm_num [duration,tau])).1
  exact fun m hm => upto.trans_lt (life m hm)

private theorem curve_derivative (b : Bool) (s : ℝ) :
    HasDerivAt (fun r => curve b 3 (tau+r)) (velocity 3 (tau+s)) s := by
  have shift : HasDerivAt (fun r : ℝ => tau+r) 1 s := (hasDerivAt_id s).const_add tau
  simpa only [curve,Function.comp_def,one_smul] using
    (((reference_derivative 3 (tau+s)).scomp s shift).add_const (tau^4 • OpeningPolynomial.row 3 (correction b)))

private def pair (b : Bool) {s : ℝ} (d : SuccessorStrong.ExactAt
    (fun r => (PeriodicIVP.flow.value (state b) r).val) (fun r => hilbert3 (PeriodicIVP.flow.value (state b) r)) s) :
    StrongPairAt (fun r => hilbert3 (PeriodicIVP.flow.value (state b) r)) (fun r => curve b 3 (tau+r)) s 1 where
  ref := field b (tau+s)
  err := (PeriodicIVP.flow.value (state b) s).val - field b (tau+s)
  ref_admissible := legal b _
  err_admissible := SuccessorStrong.admissible_sub d.legal (legal b _)
  ref5 := reg b 5 _
  err5 := SuccessorStrong.regular_sub d.spatial (reg b 5 _)
  exact_mode k := by rw [add_sub_cancel]; exact d.mode k
  reference_mode := modes b 3 _
  du := d.du
  dv := velocity 3 (tau+s)
  residual := residue b (tau+s)
  du_right := d.right
  dv_right := (curve_derivative b s).hasDerivWithinAt
  exact_equation k := by rw [add_sub_cancel]; exact d.equation k
  reference_equation := equation b _

/-- Zero opening mismatch against the shifted cubic, priced along the fresh
unforced trajectory using its full residual at absolute time τ+s. -/
theorem motion_exp (b : Bool) {h : ℝ} (ht : h ∈ Icc 0 duration) :
    l2 ((PeriodicIVP.flow.value (state b) h).val - field b (tau+h)) ≤
      Real.exp (6*h)*107*(2*tau)^3*h := by
  let M := PeriodicIVP.flow
  let v := state b
  let Y (s : ℝ) := unweight (hilbert3 (M.value v s)-curve b 3 (tau+s))
  let E (s : ℝ) := ‖Y s‖^2
  let K := (107:ℝ)*(2*tau)^3
  have K0 : 0 ≤ K := by norm_num [K,tau]
  have cU := M.continuous3 v h ht.1 (alive b ht.2)
  have cV : Continuous (fun s => curve b 3 (tau+s)) := continuous_iff_continuousAt.mpr
    (fun s => (curve_derivative b s).continuousAt)
  have cont : ContinuousOn E (Icc 0 h) :=
    ((unweight.continuous.comp_continuousOn (cU.sub cV.continuousOn)).norm).pow 2
  have law (s : ℝ) (hs : s ∈ Ico 0 h) : ∃ d, HasDerivWithinAt E d (Ioi s) s ∧
      d ≤ 2*6*E s+2*K*Real.sqrt (E s) := by
    have time := clock (show s ∈ Icc 0 duration from ⟨hs.1,hs.2.le.trans ht.2⟩)
    let P := pair b (M.equation v s hs.1 (alive b (hs.2.le.trans ht.2)))
    have t0 : 0 ≤ tau+s := add_nonneg (by norm_num [tau]) hs.1
    have grad := gradient b ⟨t0,time.2⟩
    have upper : tau+s ≤ 2*tau := time.2.trans (by norm_num [endTime,tau,duration])
    have cost := (residual_bound b time).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t0 upper 3) (by norm_num))
    simpa only [Y,E,M,v,Real.sqrt_sq (norm_nonneg _)] using strong_energy_at_bound P grad.1 grad.2 cost
  have same : hilbert3 v = curve b 3 tau := by
    apply lp.ext; funext k
    change weighted 3 v.val k = curve b 3 tau k
    rw [modes,initial]
  let R (s : ℝ) := Real.exp (6*s)*K*s
  let R' (s : ℝ) := 6*R s+Real.exp (6*s)*K
  have start : E 0 ≤ (R 0)^2 := by simp [E,Y,M,PeriodicIVP.flow.initial,same,R]
  have deriv (s : ℝ) : HasDerivAt R (R' s) s := by
    have e := ((((hasDerivAt_id s).const_mul 6).exp).mul_const K).fun_mul (hasDerivAt_id s)
    convert! e using 1
    simp only [R,R',id_eq]
    ring_nf
  have positive (s : ℝ) (hs : s ∈ Icc 0 h) : 0 ≤ R s :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le K0) hs.1
  have super (s : ℝ) (hs : s ∈ Ico 0 h) : 6*R s+K ≤ R' s := by
    apply add_le_add le_rfl
    exact le_mul_of_one_le_left K0 (Real.one_le_exp (mul_nonneg (by norm_num) hs.1))
  have result := CubicComparison.squared ht.1 cont start law positive deriv super
  have mode (k : Lattice) : (hilbert3 (M.value v h)-curve b 3 (tau+h)) k =
      weighted 3 ((M.value v h).val-field b (tau+h)) k := by
    change weighted 3 (M.value v h).val k - curve b 3 (tau+h) k = _
    simp [modes,weighted,smul_sub]
  have eq := unweight_norm (a := (M.value v h).val-field b (tau+h))
    (SuccessorStrong.admissible_sub (M.value v h).property.1 (legal b _)).1 mode
  change ‖Y h‖ = l2 _ at eq
  have le := le_of_sq_le_sq result (positive h ⟨ht.1,le_rfl⟩)
  rw [←eq]
  exact le.trans_eq (by dsimp only [R,K]; ring)

theorem motion (b : Bool) {s : ℝ} (hs : s ∈ Icc 0 duration) :
    l2 ((PeriodicIVP.flow.value (state b) s).val - field b (tau+s)) ≤ 1728*tau^6 := by
  have lo : 1/2 ≤ (Real.exp (6*s))⁻¹ := by
    rw [←Real.exp_neg]
    apply le_trans _ (Real.add_one_le_exp _)
    have small := hs.2
    norm_num [duration,tau] at small
    linarith only [small]
  have half := mul_le_mul_of_nonneg_right lo (Real.exp_pos (6*s)).le
  rw [inv_mul_cancel₀ (Real.exp_ne_zero _)] at half
  have upper : Real.exp (6*s) ≤ 2 := by linarith only [half]
  apply (motion_exp b hs).trans
  calc _ ≤ 2*107*(2*tau)^3*duration :=
         mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right upper (by norm_num))
           (by norm_num [tau])) hs.2 hs.1 (by norm_num [tau])
       _ ≤ _ := by norm_num [tau,duration]

end
end Toromi.NextWitness.Shifted
