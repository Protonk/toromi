import Toromi.NextTestGeometry
import Toromi.NextTestReference
import Toromi.NextReceiverDiscrepancy
import Toromi.NextEstimates

namespace Toromi.NextReceiver
open Sobolev PeriodicStability FixedReceiver SignedObservable CubicReference SuccessorProcedure Set Finset
noncomputable section

private theorem pair_difference (s : Bool) (u v : Coeffs) :
    weakPair (NextData.signedW s) (u-v) =
      weakPair (NextData.signedW s) u - weakPair (NextData.signedW s) v := by
  simp only [weakPair_sum, Pi.sub_apply,map_sub,sum_sub_distrib]

private theorem stress_error (s : Bool) {u v : Coeffs} (hu : admissible u) (hv : admissible v)
    (su : regular 5 u) (sv : regular 5 v) :
    |weakPair (NextData.signedW s) (bilinear u u) - weakPair (NextData.signedW s) (bilinear v v)| ≤
      23*(2*l2 v+l2 (u-v))*l2 (u-v) := by
  let A := 2*l2 v+l2 (u-v)
  let E := l2 (u-v)
  have a0 : 0 ≤ A := add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have e0 : 0 ≤ E := Real.sqrt_nonneg _
  simp only [weakPair_sum,←sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc _ ≤ ∑ i : TestIndex s, length (testKey s i)*‖testVector s i‖/2*A*E :=
             sum_le_sum fun i _ => symmetric_discrepancy (testKey s i) (testVector s i) (test_transverse s i) hu hv su sv
       _ = (∑ i : TestIndex s, length (testKey s i)*‖testVector s i‖/2)*A*E := by simp only [sum_mul]
       _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (test_gradient s) a0) e0

/-- The finite test contains several heat eigenvalues. Keep the Laplacian on
each row and charge the difference from the reference in normalized L². -/
theorem derivative_error (s : Bool) {t : ℝ} (time : t ∈ Icc 0 endTime) (v : State)
    (close : l2 (v.val-ref t) ≤ 27*t^4) :
    |weakPair (NextData.signedW s) (vectorField 1 v.val) - 4*(NextData.beta s : ℝ)*t^3| ≤ 3210*t^4 := by
  let E := l2 (v.val-ref t)
  let pair := weakPair (NextData.signedW s)
  have sqE : squareSummable (v.val-ref t) := by
    simpa only [squareSummable,regular,profile,pow_zero,one_mul] using
      SuccessorStrong.regular_sub (lower_order v.property.1.1 (by decide : 0 ≤ 5) v.property.2)
        (reference_regular 0 t)
  have leq : PeriodicStability.laplacian (v.val-ref t) = PeriodicStability.laplacian v.val - PeriodicStability.laplacian (ref t) := by
    funext k; simp [PeriodicStability.laplacian,smul_sub]
  have lap := test_laplacian s sqE
  rw [leq,pair_difference,reference_laplacian,sub_zero] at lap
  have stress := stress_error s v.property.1 (reference_admissible t) v.property.2 (reference_regular 5 t)
  have forcing := reference_forcing s time
  have split : pair (vectorField 1 v.val) =
      pair (PeriodicStability.laplacian v.val) + pair (bilinear v.val v.val) := by
    simp only [pair,weakPair_sum,vectorField,one_smul,map_add,sum_add_distrib]
  have eq : pair (vectorField 1 v.val)-4*(NextData.beta s : ℝ)*t^3 =
      pair (PeriodicStability.laplacian v.val) +
        (pair (bilinear v.val v.val)-pair (bilinear (ref t) (ref t))) +
        (pair (bilinear (ref t) (ref t))-4*(NextData.beta s : ℝ)*t^3) := by rw [split]; ring
  change |pair (vectorField 1 v.val)-_| ≤ _
  rw [eq]
  apply (abs_add_le ..).trans
  apply (add_le_add (abs_add_le ..) le_rfl).trans
  have small := time.2.trans end_small
  have tiny : E ≤ 1/100 := close.trans (by nlinarith only [pow_le_pow_left₀ time.1 small 4])
  have total : 2*l2 (ref t)+E ≤ 251/100 := by linarith [reference_size time]
  have cost := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left total (by norm_num : (0:ℝ) ≤ 23))
    (show 0 ≤ E from Real.sqrt_nonneg _)
  exact (add_le_add (add_le_add lap (stress.trans cost)) forcing).trans (by dsimp only [E] at *; linarith only [close,pow_nonneg time.1 4])

/-- A finite sum of coefficient quadratures follows the actual vector field
at the state and time of this partial flow. -/
theorem pair_right (v : State) (s : Bool) {r : ℝ} (r0 : 0 ≤ r)
    (life : before (PeriodicIVP.flow.limit v) r) :
    HasDerivWithinAt (fun t => weakPair (NextData.signedW s) (PeriodicIVP.flow.value v t).val)
      (weakPair (NextData.signedW s) (vectorField 1 (PeriodicIVP.flow.value v r).val)) (Ici r) r := by
  simp only [weakPair_sum]
  apply HasDerivWithinAt.fun_sum
  intro i _
  exact (quadrature (testVector s i)).hasFDerivAt.comp_hasDerivWithinAt r
    (OpeningWeight.coefficient_right PeriodicIVP.flow v (testKey s i) r0 life)

theorem pair_continuous (v : State) (s : Bool) {h : ℝ} (h0 : 0 ≤ h)
    (life : before (PeriodicIVP.flow.limit v) h) :
    ContinuousOn (fun t => weakPair (NextData.signedW s) (PeriodicIVP.flow.value v t).val) (Icc 0 h) := by
  simp only [weakPair_sum]
  apply continuousOn_finsetSum
  intro i _
  let eval := (lp.evalCLM ℝ (fun _ : Lattice => CVec) 2 (testKey s i)).comp PeriodicL2.unweight
  have hc := ((quadrature (testVector s i)).comp eval).continuous.comp_continuousOn
    (PeriodicIVP.flow.continuous3 v h h0 life)
  exact hc.congr (fun t _ => congrArg (quadrature (testVector s i))
    (PeriodicL2.unweight_modes (E := hilbert3 (PeriodicIVP.flow.value v t))
      (PeriodicIVP.flow.value v t).property.1.1 (fun _ => rfl) _).symm)

private theorem upper_comparison {g d : ℝ → ℝ} {b h c : ℝ} (h0 : 0 ≤ h)
    (hc : ContinuousOn g (Icc 0 h))
    (gd : ∀ r ∈ Ico 0 h, HasDerivWithinAt g (d r) (Ici r) r)
    (start : g 0 ≤ c*b^4+642*b^5)
    (price : ∀ r ∈ Ico 0 h, d r ≤ 4*c*(b+r)^3+3210*(b+r)^4) :
    g h ≤ c*(b+h)^4+642*(b+h)^5 := by
  let B (r : ℝ) := c*(b+r)^4+642*(b+r)^5
  have Bd (r : ℝ) : HasDerivAt B (4*c*(b+r)^3+3210*(b+r)^4) r := by
    have shift := (hasDerivAt_id r).const_add b
    convert! ((shift.fun_pow 4).const_mul c).fun_add ((shift.fun_pow 5).const_mul 642) using 1
    dsimp [B]; ring_nf
  exact image_le_of_deriv_right_le_deriv_boundary hc gd (by simpa [B] using start)
    (show Continuous B from continuous_iff_continuousAt.mpr (fun x => (Bd x).continuousAt)).continuousOn
    (fun r _ => (Bd r).hasDerivWithinAt) price ⟨h0,le_rfl⟩

/-- A new recipient can retain either one-sided comparison independently. The
reference and the comparison polynomial are evaluated at the same absolute clock. -/
theorem advance_comparison (v : State) (s : Bool) {b h : ℝ}
    (b0 : 0 ≤ b) (h0 : 0 ≤ h) (window : b+h ≤ endTime)
    (life : before (PeriodicIVP.flow.limit v) h) (tube : l2 (v.val-ref b) ≤ 27*b^4) :
    let c : ℝ := NextData.beta s
    let read := weakPair (NextData.signedW s)
    (c*b^4-642*b^5 ≤ read v.val →
      c*(b+h)^4-642*(b+h)^5 ≤ read (PeriodicIVP.flow.value v h).val) ∧
    (read v.val ≤ c*b^4+642*b^5 →
      read (PeriodicIVP.flow.value v h).val ≤ c*(b+h)^4+642*(b+h)^5) := by
  let c : ℝ := NextData.beta s
  let g (r : ℝ) := weakPair (NextData.signedW s) (PeriodicIVP.flow.value v r).val
  let d (r : ℝ) := weakPair (NextData.signedW s) (vectorField 1 (PeriodicIVP.flow.value v r).val)
  have hc : ContinuousOn g (Icc 0 h) := pair_continuous v s h0 life
  have alive {r : ℝ} (hr : r ≤ h) : before (PeriodicIVP.flow.limit v) r :=
    fun k hk => hr.trans_lt (life k hk)
  have hd (r : ℝ) (hr : r ∈ Ico 0 h) : HasDerivWithinAt g (d r) (Ici r) r :=
    pair_right v s hr.1 (alive hr.2.le)
  have price (r : ℝ) (hr : r ∈ Ico 0 h) : |d r-4*c*(b+r)^3| ≤ 3210*(b+r)^4 := by
    have stop : b+r ≤ endTime := by linarith only [hr.2.le,window]
    exact derivative_error s ⟨add_nonneg b0 hr.1,stop⟩ _
      (NextEstimates.shifted b0 hr.1 stop (alive hr.2.le) tube)
  have zero : g 0 = weakPair (NextData.signedW s) v.val := by simp [g,PeriodicIVP.flow.initial]
  constructor
  · intro lo
    have initial : -g 0 ≤ (-c)*b^4+642*b^5 := by rw [zero]; dsimp only [c]; linarith only [lo]
    have bound := upper_comparison h0 hc.neg (fun r hr => (hd r hr).neg) initial
      (fun r hr => by linarith only [(abs_le.mp (price r hr)).1])
    change c*(b+h)^4-642*(b+h)^5 ≤ g h
    simp only [Pi.neg_apply] at bound
    linarith only [bound]
  · intro hi
    exact upper_comparison h0 hc hd (by rw [zero]; exact hi) (fun r hr => by linarith only [(abs_le.mp (price r hr)).2])

end
end Toromi.NextReceiver
