import Toromi.CollectiveAffine

namespace Toromi.CollectiveTrial
open Sobolev PeriodicStability EndpointConversion OpeningPolynomial PeriodicL2 FixedReceiver SuccessorBudget
open Set SuccessorProcedure
noncomputable section

private def pair (b : Bool) {s : ℝ} (d : SuccessorStrong.ExactAt
    (fun r => (PeriodicIVP.flow.value (state b) r).val) (fun r => hilbert3 (PeriodicIVP.flow.value (state b) r)) s) :
    StrongPairAt (fun r => hilbert3 (PeriodicIVP.flow.value (state b) r)) (curve b 3) s 1 where
  ref := field b s
  err := (PeriodicIVP.flow.value (state b) s).val - field b s
  ref_admissible := legal b s
  err_admissible := SuccessorStrong.admissible_sub d.legal (legal b s)
  ref5 := reg b 5 s
  err5 := SuccessorStrong.regular_sub d.spatial (reg b 5 s)
  exact_mode k := by rw [add_sub_cancel]; exact d.mode k
  reference_mode := modes b 3 s
  du := d.du
  dv := row 3 (jet b)
  residual := residue b s
  du_right := d.right
  dv_right := by
    apply HasDerivAt.hasDerivWithinAt
    change HasDerivAt (fun x : ℝ => row 3 (seed b) + x • row 3 (jet b)) (row 3 (jet b)) s
    simpa only [id_eq,one_smul,zero_add] using
      (hasDerivAt_const s (row 3 (seed b))).fun_add ((hasDerivAt_id s).smul_const (row 3 (jet b)))
  exact_equation k := by rw [add_sub_cancel]; exact d.equation k
  reference_equation := equation b s

theorem motion (b : Bool) {h : ℝ} (ht : h ∈ Icc 0 step) :
    l2 ((PeriodicIVP.flow.value (state b) h).val-field b h) ≤ 38*h^2 := by
  let M := PeriodicIVP.flow
  let W := state b
  let Y (s : ℝ) := unweight (hilbert3 (M.value W s)-curve b 3 s)
  let E (s : ℝ) := ‖Y s‖^2
  have live {s : ℝ} (hs : s ≤ step) : before (M.limit W) s := fun m hm => hs.trans_lt ((life_mass b).1 m hm)
  have contU := M.continuous3 W h ht.1 (live ht.2)
  have cv : Continuous (curve b 3) := by unfold curve; fun_prop
  have cont : ContinuousOn E (Icc 0 h) :=
    ((unweight.continuous.comp_continuousOn (contU.sub cv.continuousOn)).norm).pow 2
  have law (s : ℝ) (hs : s ∈ Ico 0 h) : ∃ d, HasDerivWithinAt E d (Ioi s) s ∧
      d ≤ 2*10*E s + 2*(74*s)*Real.sqrt (E s) := by
    have time : s ∈ Icc 0 step := ⟨hs.1,hs.2.le.trans ht.2⟩
    let P := pair b (M.equation W s hs.1 (live time.2))
    have g := gradient b time
    simpa only [E,Y,M,W,Real.sqrt_sq (norm_nonneg _)] using
      strong_energy_at_bound P g.1 g.2 (residual_bound b time)
  have same : hilbert3 W = row 3 (seed b) := rfl
  have init : E 0 ≤ (38*(0:ℝ)^2)^2 := by simp [E,Y,M,PeriodicIVP.flow.initial,curve,same]
  have super (s : ℝ) (hs : s ∈ Ico 0 h) : 10*(38*s^2)+74*s ≤ 76*s := by
    have small := hs.2.le.trans ht.2
    change s ≤ 1/262144 at small
    nlinarith only [mul_nonneg hs.1 (sub_nonneg.mpr small)]
  have positive (s : ℝ) (hs : s ∈ Icc 0 h) : 0 ≤ (38:ℝ)*s^2 := by positivity
  have result := CubicComparison.squared ht.1 cont init law positive
    (fun s => by convert! ((hasDerivAt_id s).fun_pow 2).const_mul (38:ℝ) using 1; simp; ring) super
  have mode (k) : (hilbert3 (M.value W h)-curve b 3 h) k = PeriodicStability.weighted 3 ((M.value W h).val-field b h) k := by
    change PeriodicStability.weighted 3 (M.value W h).val k - curve b 3 h k = _
    simp [modes,PeriodicStability.weighted,smul_sub]
  have eq := unweight_norm (a := (M.value W h).val-field b h)
    (SuccessorStrong.admissible_sub (M.value W h).property.1 (legal b h)).1 mode
  change ‖Y h‖ = l2 _ at eq
  rw [←eq]
  exact le_of_sq_le_sq result (by have := ht.1; positivity)

end
end Toromi.CollectiveTrial
