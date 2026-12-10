import Toromi.NextWitness

namespace Toromi.NextWitness
open Sobolev PeriodicStability EndpointConversion ThirdInput SignedObservable
noncomputable section
set_option maxRecDepth 262144
set_option maxHeartbeats 64000000

private def support := (snapshot true).map Mode.k ++ (snapshot false).map Mode.k

private theorem spectrum_check : support.all (fun k =>
    decide ((coeff (snapshot true) k).absSq = (coeff (snapshot false) k).absSq)) = true := by
  decide +kernel

theorem spectrum (k : Lattice) : ‖(state true).val k‖ = ‖(state false).val k‖ := by
  have eq (q : Wave) : (coeff (snapshot true) q).absSq = (coeff (snapshot false) q).absSq := by
    by_cases h : q ∈ support
    · exact of_decide_eq_true (List.all_eq_true.mp spectrum_check q h)
    · have nope : ¬(q ∈ (snapshot true).map Mode.k ∨ q ∈ (snapshot false).map Mode.k) :=
        fun j => h (List.mem_append.mpr j)
      rw [coeff_outside _ _ (fun x => nope (Or.inl x)),coeff_outside _ _ (fun x => nope (Or.inr x))]
  have sq := congrArg (fun z : ℚ => (z : ℝ)) (eq (wave k))
  rw [←coefficient_norm_sq,←coefficient_norm_sq] at sq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp sq

private theorem old_tables : CubicData.readB (snapshot true) (snapshot true) =
    CubicData.readB (snapshot false) (snapshot false) := by decide +kernel

theorem old_rate : rateAt (state true).val = rateAt (state false).val := by
  have link (b : Bool) : rateAt (state b).val = (CubicData.readB (snapshot b) (snapshot b) : ℝ) := by
    change quadrature direction (bilinear (coefficients _) (coefficients _) n) = _
    rw [←FiniteEvolution.bilinear,CubicData.readB_spec]
    change (inner ℂ direction (coefficients _ n)).re = _
    simp [direction,PiLp.inner_apply,Fin.sum_univ_three,RCLike.inner_apply,coefficients,
      n,CubicData.key,CubicData.read,wave,Interpretation.component,Interpretation.embed,sub_eq_add_neg]
  rw [link,link,old_tables]

/-- Even the complete signed-key norm spectrum and the prior nonlinear rate, supplied
alongside the old signed reading at this fixed clock and mass, cannot decide the
strict sign of the next full generator reading on all packet realizations. -/
theorem no_sign_rule : ¬ ∃ rule : ℝ → ℝ → (Lattice → ℝ) → Bool,
    ∀ v : SuccessorProcedure.State, CubicHandoff.Enclosure SuccessorBudget.tau 16 v →
      (rule (CubicClock.measured v) (rateAt v.val) (fun k => ‖v.val k‖) = true ↔
        0 < NextReceiver.Y (vectorField 1 v.val NextReceiver.m)) := by
  rintro ⟨rule,h⟩
  have t : 0 < SuccessorBudget.tau^4/16 := by norm_num [SuccessorBudget.tau]
  have positive := (h (state true) (receives true)).mpr (t.trans opposite.1)
  rw [(old_reading true).trans (old_reading false).symm,old_rate,funext spectrum] at positive
  have impossible := (h (state false) (receives false)).mp positive
  linarith only [impossible,opposite.2,t]

end
end Toromi.NextWitness
