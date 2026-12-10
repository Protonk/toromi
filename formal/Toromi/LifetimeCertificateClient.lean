import Toromi.LifetimeCertificateRows
import Toromi.LifetimeTail

namespace Toromi.Lifetime.Certificate
open Sobolev PeriodicStability EndpointConversion GlobalControl SuccessorProcedure Real
noncomputable section

/-- The initial table of the signed, two-frequency rejoin client. -/
def signedInput : Poly :=
  [⟨⟨-1,0,0⟩,ThreeShear.realVec 0 (1/24) 0⟩,
   ⟨⟨1,0,0⟩,ThreeShear.realVec 0 (1/24) 0⟩,
   ⟨⟨0,-2,0⟩,⟨⟨0,0⟩,⟨0,0⟩,⟨0,-1/100⟩⟩⟩,
   ⟨⟨0,2,0⟩,⟨⟨0,0⟩,⟨0,0⟩,⟨0,1/100⟩⟩⟩]

def signedState : State := ⟨coefficients signedInput,
  FiniteEvolution.admissible _ (by decide +kernel) (by decide +kernel) (by decide +kernel),
  finite_square_summable 5 _⟩

/-- Any finite admissible input can independently certify a terminal bound. -/
theorem finite_terminal (p : Poly) (a : State) (ha : a.val = coefficients p)
    {M : ℝ} (hm : (ProducedMode.majorant 0 p : ℝ) ≤ M) (small : M < 1) :
    Real.exp (-2*M) ≤ observable a := by
  have hp : profile 0 (coefficients p) = fun k => ‖coefficients p k‖ := by funext k; simp [profile]
  have mass := fourier_majorant 0 p
  rw [hp] at mass
  have row (k : Lattice) : negativeRow (coefficients p) k ≤ ‖coefficients p k‖ := by
    by_cases h : k = 0
    · subst k; simp [negativeRow, ← ha, a.property.1.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ((inv_le_one₀ (zero_lt_one.trans_le (frequency_gap h))).2 (frequency_gap h))
  have sm := Summable.of_nonneg_of_le (fun _ => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) row mass.1
  have x : minusOne a.val ≤ M := by rw [ha]; exact (sm.tsum_le_tsum row mass.1).trans (mass.2.trans hm)
  have ent : minusOne (PeriodicIVP.flow.value a 0).val < 1 := by
    rw [PeriodicIVP.flow.initial]; exact x.trans_lt small
  have obs := lower_of_small_entry a (flowPrefix a).zero_mem ent
  rw [PeriodicIVP.flow.initial] at obs
  apply le_trans _ obs
  apply Real.exp_le_exp.mpr
  simp only [flowAction,intervalIntegral.integral_same,zero_add]
  linarith

/-- A concrete rational interval for the actual infinite-dimensional flow.
This replay obtains its lower endpoint independently from the entry theorem. -/
theorem signed_actual : observable signedState ∈ Set.Icc (4/5:ℝ) 1 := by
  have tab : ProducedMode.majorant 0 signedInput = 31/300 := by decide +kernel
  have h := finite_terminal signedInput signedState rfl (M := 31/300) (by rw [tab]; norm_num) (by norm_num)
  have e := pow_lower_exp (-2*(31/300)) 4 (by decide) (by norm_num)
  exact ⟨le_trans (by norm_num) (e.trans h),G_le_one _⟩

end
end Toromi.Lifetime.Certificate
