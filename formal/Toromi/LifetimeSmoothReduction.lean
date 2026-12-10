import Toromi.LifetimeSmoothing
import Toromi.LifetimeReduction

namespace Toromi.Lifetime
open SuccessorProcedure

/-- Physical spatial smoothness on the periodic torus, the native maximal time,
and a single H⁵ bound on an entire family of finite rational polynomial trials. -/
theorem smooth_breakdown_iff_small_trials :
    (∃ (a : State) (m : ℝ), SpatiallySmooth a ∧ PeriodicIVP.flow.limit a = some m) ↔ SmallTrials :=
  smooth_breakdown_iff.trans breakdown_iff_small_trials

end Toromi.Lifetime
