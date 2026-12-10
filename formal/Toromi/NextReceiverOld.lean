import Toromi.NextReceiverSelf
import Toromi.NextReceiverOldData
import Toromi.NextWitness

namespace Toromi.NextReceiver.Old
open Sobolev PeriodicStability EndpointConversion FixedReceiver SuccessorProcedure SuccessorBudget
open OpeningPolynomial (coeff_merge coeff_scale)
open CubicReference CubicHandoff CubicClock ThirdInput SignedObservable MeasureTheory Set
noncomputable section

def state (pos : Bool) : State :=
  ⟨coefficients (snapshot pos),FiniteEvolution.admissible _ (checks pos).1 (checks pos).2.1 (checks pos).2.2.1,
    finite_square_summable 5 _⟩

private theorem clock : (ProducedMode.tau : ℝ) = tau := by norm_num [ProducedMode.tau,tau]

theorem difference (pos : Bool) : (state pos).val-ref tau = coefficients (offset pos) := by
  change coefficients (Sparse.merge _ _) - _ = _
  simp only [coeff_merge,CubicData.reference,coeff_scale,Rat.cast_pow,clock,ref,polynomial]
  abel

theorem opening (pos : Bool) : (state pos).val = ref tau + receiverCosine (amplitude pos : ℝ) := by
  have h : coefficients (offset pos) = receiverCosine (amplitude pos : ℝ) := by
    funext k
    have on (q : Lattice) (hq : q = n ∨ q = -n) :
        coefficients (offset pos) q = receiverCosine (amplitude pos : ℝ) q := by
      have row (q : Lattice) (hq : q=n ∨ q= -n)
          (eq : coeff (offset pos) (wave q) =
            ThreeShear.realVec 0 (amplitude pos/2) (-(amplitude pos)/2)) :
          coefficients (offset pos) q = receiverCosine (amplitude pos : ℝ) q := by
        change packed (coeff (offset pos) (wave q)) = _
        rw [eq,receiverCosine,if_pos hq]
        ext j
        fin_cases j <;> apply Complex.ext <;> norm_num [packed,ThreeShear.realVec,Interpretation.component,Interpretation.embed,
          direction,Matrix.cons_val_two]
        ring
      rcases hq with rfl | rfl
      · exact row _ (.inl rfl) (pair_rows pos).1
      · exact row _ (.inr rfl) (pair_rows pos).2
    by_cases hk : k = n ∨ k = -n
    · exact on k hk
    · rw [receiverCosine,if_neg hk]
      apply coefficients_zero
      apply coeff_outside
      simp only [offset,NextWitness.cosine,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
      intro eq
      apply hk
      rcases eq with a | a
      · exact Or.inr (congrArg seat a)
      · exact Or.inl (congrArg seat a)
  exact sub_eq_iff_eq_add.mp ((difference pos).trans h) |>.trans (add_comm ..)

theorem spectrum (k : Lattice) : ‖(state true).val k‖ = ‖(state false).val k‖ := by
  rw [opening,opening]
  by_cases hk : k=n ∨ k= -n
  · have atKey : ref tau k = 0 := by
      rcases hk with rfl | rfl
      · exact blind _
      · rw [(reference_admissible tau).2.1,blind]
        ext j
        simp [conjVec]
    simp only [Pi.add_apply,atKey,zero_add,receiverCosine,if_pos hk,norm_smul]
    norm_num [amplitude,ProducedMode.tau]
  · simp [receiverCosine,hk]

theorem readings (pos : Bool) : measured (state pos) = (amplitude pos : ℝ) := by
  change quadrature direction ((state pos).val n) = _
  rw [opening,cosine_shift,blind,map_zero,zero_add]

theorem initial_rate (pos : Bool) : rateAt (state pos).val = rateAt (ref tau) := by
  rw [opening,rateAt,self_coefficient _ (reference_admissible _)]; rfl

theorem close (pos : Bool) : l2 ((state pos).val-ref tau) ≤ 391*tau^4 := by
  rw [difference]
  have N := finite_norm_sq 0 (offset pos)
  have h : profile 0 (coefficients (offset pos)) = fun k => ‖coefficients (offset pos) k‖ := by
    funext k; simp [profile]
  rw [h] at N
  change l2 (coefficients (offset pos))^2 = _ at N
  have bound := (Rat.cast_le (K := ℝ)).mpr (checks pos).2.2.2.2
  push_cast at bound
  rw [clock,←N] at bound
  exact le_of_sq_le_sq bound (by positivity)

theorem positive_receipt : Enclosure tau 16 (state true) := by
  have mass := NextWitness.weighted_table (snapshot true)
  refine ⟨mass.1,mass.2.trans (by exact_mod_cast (checks true).2.2.2.1),close true,?_⟩
  rw [readings]
  norm_num [amplitude,ProducedMode.tau,tau]

theorem negative_rejected : ¬ Enclosure tau 16 (state false) := by
  intro packet
  have low := packet.signed.1
  rw [readings] at low
  norm_num [amplitude,ProducedMode.tau,tau] at low

theorem life (pos : Bool) : before (PeriodicIVP.flow.limit (state pos)) duration := by
  have mass := NextWitness.weighted_table (snapshot pos)
  have total : (∑' k, EndpointConversion.weighted ((state pos).val) k) ≤ 16 :=
    mass.2.trans (by exact_mod_cast (checks pos).2.2.2.1)
  have h := OpeningWeight.restart_from PeriodicIVP.flow (state pos) (a := 0) le_rfl (PeriodicIVP.flow.positive _)
    (by rw [PeriodicIVP.flow.initial]; exact mass.1)
    (by simpa only [PeriodicIVP.flow.initial] using total)
  exact fun m hm => (show duration ≤ 0+2*tau by norm_num [duration,tau]).trans_lt (h.1 m hm)

end
end Toromi.NextReceiver.Old
