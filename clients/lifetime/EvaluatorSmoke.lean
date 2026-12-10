import Toromi.LifetimeEvaluateTrial

namespace LifetimeEvaluatorClient
open Toromi Toromi.Sobolev Toromi.Lifetime.Approximation Toromi.Lifetime.Arithmetic

/-- The constant-in-time field e₃ cos(x)/2. Its nonzero defect is viscosity at
the two signed unit frequencies. -/
def constantShear : Table where
  support := {(1,0,0),(-1,0,0)}
  rows _ j imag :=
    ⟨.ofCoeff ([if j = 2 ∧ imag = false then 1/4 else 0] : List ℚ).toFinsupp⟩

private def weight := (constantShear.multiplierEvaluator (1/8) (by norm_num)).get (1/20) (by norm_num)
private def defect := (constantShear.residualEvaluator (1/8) (by norm_num)).get (1/20) (by norm_num)
private def upper := (constantShear.upperEvaluator (1/8) (by norm_num)).get (1/20) (by norm_num)

#eval (weight,defect,upper)
#guard weight.width ≤ 1/20 ∧ weight.lo > 9/10
#guard defect.width ≤ 1/20 ∧ defect.lo > 0
#guard upper.width ≤ 1/20 ∧ upper.lo > 1

end LifetimeEvaluatorClient
