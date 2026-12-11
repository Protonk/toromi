import Toromi.LifetimeSmoothing
import Toromi.LifetimeReduction
import Toromi.LifetimeEndpoint

namespace Toromi.Lifetime
open SuccessorProcedure

/-- Physical spatial smoothness on the periodic torus, the native maximal time,
and a single H⁵ bound on an entire family of finite rational polynomial trials. -/
theorem smooth_breakdown_iff_small_trials :
    (∃ (a : State) (m : ℝ), SpatiallySmooth a ∧ PeriodicIVP.flow.limit a = some m) ↔ SmallTrials :=
  smooth_breakdown_iff.trans breakdown_iff_small_trials

/-- Finite trials for smooth breakdown with the lattice endpoint coefficient
and the same H⁵ radius controlling every initial table. -/
theorem smooth_breakdown_iff_bounded_trials :
    (∃ (a : State) (m : ℝ), SpatiallySmooth a ∧ PeriodicIVP.flow.limit a = some m) ↔
      BoundedTrials (2519/1200) :=
  smooth_breakdown_iff.trans (breakdown_iff_bounded_trials_of_endpoint
    (by norm_num : (0:ℝ) < 2519/1200) finite_endpoint_lattice)

end Toromi.Lifetime
