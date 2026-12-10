import Toromi.CollectiveResult
import Toromi.HalfPeriod
import Toromi.GlobalControlReceipt

namespace Toromi.ControlRefusals
open Sobolev PeriodicStability EndpointConversion SuccessorProcedure FixedReceiver Finset Set
noncomputable section

/-- The ordinary max-radius-one cube, counting each signed key once. At zero the
totalized reciprocal vanishes, as it does in the infinite lattice sum. -/
def ordinaryCube : ℚ :=
  ∑ k ∈ cube 1, 1 / ((k.1:ℚ)^2 + (k.2.1:ℚ)^2 + (k.2.2:ℚ)^2)^2

theorem wrong_lattice : ordinaryCube = 89/9 ∧ ¬ ordinaryCube < 9 := by decide +kernel

def lowPair := Sparse.merge (CollectiveTrial.cosine ⟨1,0,0⟩ 0 1 0)
  (CollectiveTrial.cosine ⟨0,1,0⟩ 0 0 1)

/-- With K=L=1 the low-low term reaches the receiving shell. -/
theorem low_low_reaches :
    isReal lowPair = true ∧ isSolenoidal lowPair = true ∧ meanZero lowPair = true ∧
    (coeff (Sparse.B lowPair lowPair) ⟨1,1,0⟩).z.im = -1/4 := by decide +kernel

private def oddMode := CollectiveTrial.cosine ⟨0,0,1⟩ (ProducedMode.tau^4) 0 0
private def oddRows := Sparse.merge oddMode (CubicData.reference ProducedMode.tau)

set_option maxRecDepth 262144 in
set_option maxHeartbeats 64000000 in
private theorem odd_data :
    isReal oddRows = true ∧ isSolenoidal oddRows = true ∧ meanZero oddRows = true ∧
    NextWitness.tableWeight oddRows ≤ 128 ∧
    Collision.hsq 0 oddMode = ProducedMode.tau^8/2 ∧
    (coeff oddRows ⟨0,0,1⟩).x.re = ProducedMode.tau^4/2 := by
  simp only [oddRows,CubicData.reference,CubicData.cache2_eq,CubicData.cache3_eq]
  decide +kernel

def oddState : State := ⟨coefficients oddRows,
  FiniteEvolution.admissible _ odd_data.1 odd_data.2.1 odd_data.2.2.1, finite_square_summable 5 _⟩

/-- A legal nonsymmetric receipt at the same absolute clock and tube as Goal B. -/
theorem parity_refused :
    Summable (EndpointConversion.weighted oddState.val) ∧ (∑' k, EndpointConversion.weighted oddState.val k) ≤ 128 ∧
    l2 (oddState.val-CubicReference.ref SuccessorBudget.tau) ≤ 391*SuccessorBudget.tau^4 ∧
    ¬ HalfPeriod.supported oddState.val := by
  have mass := NextWitness.weighted_table oddRows
  have clk : (ProducedMode.tau:ℝ) = SuccessorBudget.tau := by norm_num [ProducedMode.tau,SuccessorBudget.tau]
  refine ⟨mass.1,mass.2.trans (by exact_mod_cast odd_data.2.2.2.1),?_,?_⟩
  · have diff : oddState.val-CubicReference.ref SuccessorBudget.tau = coefficients oddMode := by
      change coefficients (Sparse.merge _ _) - _ = _
      simp only [OpeningPolynomial.coeff_merge,CubicData.reference,OpeningPolynomial.coeff_scale,
        Rat.cast_pow,clk,CubicReference.ref,CubicReference.polynomial]
      abel
    have sq := finite_norm_sq 0 oddMode
    rw [odd_data.2.2.2.2.1] at sq
    have eq : profile 0 (coefficients oddMode) = fun k => ‖coefficients oddMode k‖ := by funext k; simp [profile]
    rw [eq] at sq
    rw [diff]
    apply le_of_sq_le_sq _ (by positivity)
    change (totalSize _ )^2 ≤ _
    rw [sq]
    norm_num [ProducedMode.tau,SuccessorBudget.tau]
  · intro all
    have h := all (0,0,1) (by decide)
    have first := congrArg (fun z : CVec => (z 0).re) h
    change ((coeff oddRows ⟨0,0,1⟩).x.re : ℝ) = 0 at first
    rw [odd_data.2.2.2.2.2] at first
    norm_num [ProducedMode.tau] at first

/-- Either sign and every physical clock in the frozen trial fail the original target. -/
theorem no_receiving_clock : ¬ ∃ (b : Bool) (t : ℝ), 0 ≤ t ∧ t ≤ 1/262144 ∧
    1/64 ≤ 2*‖CollectiveShell.block (CollectiveShell.annulus 4)
      (PeriodicIVP.flow.value (CollectiveTrial.state b) t).val‖ := by
  rintro ⟨b,t,ht,stop,claim⟩
  exact (not_le_of_gt (CollectiveTrial.threshold_refused b
    ⟨ht,by simpa [CollectiveTrial.step] using stop⟩)) (by simpa [CollectiveTrial.eta] using claim)

end
end Toromi.ControlRefusals
