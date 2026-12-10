import Toromi.Client.CubicLiterals

namespace Toromi.CubicExactSummary
open CubicLiterals

theorem submitted : ordered_rate[1]! = (-1/4194304 : ℚ) ∧
    rate[1]! = (-1/4194304 : ℚ) := by decide +kernel

end Toromi.CubicExactSummary
