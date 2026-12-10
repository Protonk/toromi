import Toromi.LifetimeTrialCode

namespace TrialCodeReview
open Toromi Toromi.Lifetime.Approximation

/-- A one-sided raw mode is completed by its conjugate partner. The first
duplicate row stores the rational time polynomial (1 + 2t) + i. -/
def sample : TrialCode :=
  [((1,0,0),(([],[]),([],[]),([1,2],[1]))),
   ((1,0,0),(([],[]),([],[]),([99],[])))]

example : Encodable TrialCode := inferInstance

/-- info: true -/
#guard_msgs in
#eval decide (
  (sample.readRat (1/2) (1,0,0)).z = ⟨1,1/2⟩ ∧
  (sample.readRat (1/2) (-1,0,0)).z = ⟨1,-1/2⟩ ∧
  sample.readRat (1/2) (0,0,0) = Vec.zero)

end TrialCodeReview
