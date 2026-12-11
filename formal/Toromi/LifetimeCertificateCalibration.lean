import Toromi.LifetimeCertificateActual
import Toromi.LifetimeComparisonDensity
import Toromi.LifetimeComparisonProjection
import Toromi.LifetimeRowEvaluation

namespace Toromi.Lifetime.Certificate
open Sobolev PeriodicStability EndpointConversion GlobalControl SuccessorProcedure Finset
noncomputable section

/-- Sum exact rational coefficient amplitudes on a single frequency shell. -/
private theorem exactShellMass (U : Poly) (d : ℚ) (q : Lattice → ℚ)
    (rows : ∀ k ∈ Arithmetic.seats U,
      (wave k).sq = d ∧ 0 ≤ q k ∧ (coeff U (wave k)).absSq = (q k)^2) :
    minusOne (coefficients U) = (∑ k ∈ Arithmetic.seats U, q k : ℚ) / Real.sqrt (d : ℝ) := by
  have off (k : Lattice) (hk : k ∉ Arithmetic.seats U) : coefficients U k = 0 := by
    apply coefficients_zero _ _ (coeff_outside _ _ ?_)
    intro h
    obtain ⟨m,hm,e⟩ := List.mem_map.mp h
    exact hk (List.mem_toFinset.mpr (List.mem_map.mpr ⟨m, hm, congrArg seat e⟩))
  rw [minusOne, tsum_eq_sum (s := Arithmetic.seats U) (fun k hk => by simp [negativeRow, off k hk])]
  push_cast
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro k hk
  obtain ⟨key, pos, row⟩ := rows k hk
  have len := frequency_sq k
  rw [key] at len
  have mag := coefficient_norm_sq U k
  rw [row, Rat.cast_pow] at mag
  have amp : ‖coefficients U k‖ = (q k : ℝ) := (sq_eq_sq₀ (norm_nonneg _) (by exact_mod_cast pos)).mp mag
  rw [negativeRow, amp, ←len, Real.sqrt_sq (show 0 ≤ length k from norm_nonneg _)]
  ring

/-- Exact inverse-frequency masses of the six input rows and twelve nonlinear rows. -/
theorem centre_masses :
    minusOne centreState.val = 101/50 ∧
    minusOne (bilinear centreState.val centreState.val) = (401/10000) / Real.sqrt 2 := by
  let input : Lattice → ℚ := fun k => if k.1 = 0 then 1/200 else 1
  let output : Lattice → ℚ := fun k => if k.1 = 0 then 1/40000 else 1/200
  have a := exactShellMass centre 1 input (by decide +kernel)
  have b := exactShellMass mixed 2 output (by decide +kernel)
  have sa : ∑ k ∈ Arithmetic.seats centre, input k = 101/50 := by decide +kernel
  have sb : ∑ k ∈ Arithmetic.seats mixed, output k = 401/10000 := by decide +kernel
  have flow : bilinear centreState.val centreState.val = coefficients mixed :=
    funext (fun k => (FiniteEvolution.bilinear centre centre k).symm)
  rw [sa] at a
  rw [sb] at b
  rw [flow]
  exact ⟨by simpa [centreState] using a, by simpa using b⟩

/-- Every state in the certified open ball starts strictly above the mass-two entry test. -/
theorem centre_ball_above_two (v : State) (h : minusOne (v.val - centreState.val) < 1/50) :
    2 < minusOne v.val := by
  have summableMass (u : State) := (summable_masses u.property.1.1
    (lower_order u.property.1.1 (by decide : 3 ≤ 5) u.property.2)).1
  have gap := negative_gap (summableMass v) (summableMass centreState)
    (negative_sub_sum (summableMass v) (summableMass centreState)).1
  linarith [(abs_le.mp gap).1, centre_masses.1]

end
end Toromi.Lifetime.Certificate
