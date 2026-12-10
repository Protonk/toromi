import Toromi.CubicHandoff
import Toromi.NextWitnessData
import Toromi.NextReceiverBase

namespace Toromi.NextWitness
open Sobolev PeriodicStability EndpointConversion SuccessorProcedure CubicClock CubicReference
open FixedReceiver OpeningPolynomial ThirdInput SignedObservable SuccessorBudget
noncomputable section

def state (b : Bool) : State :=
  ⟨coefficients (snapshot b),FiniteEvolution.admissible _ (legal_rows b).1
    (legal_rows b).2.1 (legal_rows b).2.2, finite_square_summable 5 _⟩

private theorem clock : (ProducedMode.tau : ℝ) = tau := by norm_num [ProducedMode.tau,tau]

private theorem difference (b : Bool) : (state b).val - CubicReference.ref tau = coefficients (offset b) := by
  change coefficients (Sparse.merge _ _) - _ = _
  simp only [coeff_merge,CubicData.reference,coeff_scale,Rat.cast_pow,clock,CubicReference.ref,CubicReference.polynomial]
  abel

private theorem measured_table (u : Poly) : quadrature direction (coefficients u n) =
    (CubicData.read (coeff u CubicData.key) : ℝ) := by
  change (inner ℂ direction (coefficients u n)).re = _
  simp [direction,PiLp.inner_apply,Fin.sum_univ_three,RCLike.inner_apply,coefficients,
    n,CubicData.key,CubicData.read,wave,Interpretation.component,Interpretation.embed,sub_eq_add_neg]

theorem old_reading (b : Bool) : measured (state b) = tau^4/32 := by
  change quadrature direction (coefficients _ n) = _
  rw [measured_table,(receiver_rows b).1]
  push_cast
  rw [clock]

theorem weighted_table (p : Poly) :
    Summable (EndpointConversion.weighted (coefficients p)) ∧
    (∑' k, EndpointConversion.weighted (coefficients p) k) ≤ (tableWeight p : ℝ) := by
  let S := (p.map Mode.k).toFinset
  let eqv : Wave ≃ Lattice := ⟨seat,wave,fun _ => rfl,fun _ => rfl⟩
  let W k := EndpointConversion.weighted (coefficients p) (eqv k)
  have off (k : Wave) (hk : k ∉ S) : W k = 0 := by
    have zero := coeff_outside p k (fun h => hk (List.mem_toFinset.mpr h))
    change 2^l1Length (seat k)*‖coefficients p (seat k)‖ = 0
    rw [coefficients_zero p (seat k) zero,norm_zero,mul_zero]
  have h : HasSum W (∑ k ∈ S,W k) := hasSum_sum_of_ne_finset_zero (s := S) off
  have bound (k : Wave) : W k ≤ ((2:ℚ)^ThreeShear.length₁ k * ThreeShear.mass (coeff p k) : ℝ) := by
    change (2:ℝ)^ThreeShear.length₁ k*‖packed (coeff p k)‖ ≤ _
    push_cast
    exact mul_le_mul_of_nonneg_left (packed_mass _) (by positivity)
  refine ⟨eqv.summable_iff.mp h.summable,?_⟩
  rw [←eqv.tsum_eq,show (∑' k, EndpointConversion.weighted (coefficients p) (eqv k)) = ∑ k ∈ S,W k from h.tsum_eq]
  exact (Finset.sum_le_sum (fun k _ => bound k)).trans_eq (by simp [tableWeight,S])


private theorem distance_sq (b : Bool) : l2 ((state b).val - CubicReference.ref tau)^2 =
    (Collision.hsq 0 (offset b) : ℝ) := by
  rw [difference]
  have eq : profile 0 (coefficients (offset b)) = fun k => ‖coefficients (offset b) k‖ := by
    funext k; simp [profile]
  simpa only [eq,l2] using finite_norm_sq 0 (offset b)

theorem receives (b : Bool) : CubicHandoff.Enclosure tau 16 (state b) := by
  have mass := weighted_table (snapshot b)
  refine ⟨mass.1,mass.2.trans (by exact_mod_cast (budget b).1),?_,?_⟩
  · have bound := (Rat.cast_le (K := ℝ)).mpr (budget b).2
    push_cast at bound
    rw [clock,←distance_sq] at bound
    exact le_of_sq_le_sq bound (by positivity)
  · rw [old_reading]
    constructor <;> nlinarith only [show 0 ≤ tau^4 by positivity]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 64000000 in
private theorem tight_tables (b : Bool) :
    tableWeight (snapshot b) < 9 ∧ Collision.hsq 0 (offset b) = 17/1024*ProducedMode.tau^8 ∧
    coeff (snapshot b) CubicData.key = ThreeShear.realVec 0 (ProducedMode.tau^4/64) (-ProducedMode.tau^4/64) := by
  cases b <;> simp only [snapshot,CubicData.reference,CubicData.cache2_eq,CubicData.cache3_eq] <;> decide +kernel

/-- The common old velocity includes its complete complex polarization. The
exact squared distance and strict analytic budget use the actual coefficient field. -/
theorem tight_inputs (b : Bool) :
    (∑' k, EndpointConversion.weighted (state b).val k) < 9 ∧
    l2 ((state b).val - CubicReference.ref tau)^2 = (17/1024)*tau^8 ∧
    (state b).val n = packed (ThreeShear.realVec 0 (ProducedMode.tau^4/64) (-ProducedMode.tau^4/64)) := by
  refine ⟨(weighted_table (snapshot b)).2.trans_lt (by exact_mod_cast (tight_tables b).1),?_,?_⟩
  · rw [distance_sq,(tight_tables b).2.1]
    push_cast
    rw [clock]
  · exact congrArg packed (tight_tables b).2.2

theorem full_old_coefficient : (state true).val n = (state false).val n :=
  (tight_inputs true).2.2.trans (tight_inputs false).2.2.symm

/-- Both witnesses also realize every larger incoming mass budget, including
the doubled budgets returned by the earlier handoff steps. -/
theorem receives_mass (b : Bool) {M : ℝ} (h : 16 ≤ M) : CubicHandoff.Enclosure tau M (state b) :=
  { receives b with analytic := (receives b).analytic.trans h }

private theorem Y_table (u : Poly) : NextReceiver.Y (coefficients u NextReceiver.m) =
    (Y (coeff u m) : ℝ) := by
  rw [NextReceiver.Y_eq]
  simp [NextReceiver.m,coefficients,wave,m,Y,Interpretation.component,Interpretation.embed]

theorem empty_receiver (b : Bool) : (state b).val NextReceiver.m = 0 :=
  coefficients_zero _ _ (receiver_rows b).2

theorem rate_eq (b : Bool) : NextReceiver.Y (vectorField 1 (state b).val NextReceiver.m) =
    (readB (snapshot b) (snapshot b) : ℝ) := by
  rw [vectorField,PeriodicStability.laplacian,empty_receiver,smul_zero,smul_zero,zero_add]
  change NextReceiver.Y (bilinear (coefficients _) (coefficients _) _) = _
  rw [←FiniteEvolution.bilinear,Y_table]
  exact congrArg (fun v => (Y v : ℝ)) (Sparse.at_B _ _ _)

theorem opposite :
    tau^4/16 < NextReceiver.Y (vectorField 1 (state true).val NextReceiver.m) ∧
    NextReceiver.Y (vectorField 1 (state false).val NextReceiver.m) < -tau^4/16 := by
  rw [rate_eq,rate_eq,←clock]
  exact_mod_cast opposite_rows

theorem obstruction :
    ∃ v w : State, CubicHandoff.Enclosure tau 16 v ∧ CubicHandoff.Enclosure tau 16 w ∧
      measured v = measured w ∧ v.val NextReceiver.m = 0 ∧ w.val NextReceiver.m = 0 ∧
      tau^4/16 < NextReceiver.Y (vectorField 1 v.val NextReceiver.m) ∧
      NextReceiver.Y (vectorField 1 w.val NextReceiver.m) < -tau^4/16 :=
  ⟨state true,state false,receives true,receives false,(old_reading true).trans (old_reading false).symm,
    empty_receiver true,empty_receiver false,opposite⟩

end
end Toromi.NextWitness
