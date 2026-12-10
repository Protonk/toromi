import Toromi.LifetimeMinimumEvaluator
import Toromi.LifetimeSearchComplete

namespace Toromi.Lifetime
open Approximation Arithmetic

/-- Rational enclosures of the attained minimum on the closed H⁵ ball.
The finite grid can have very many centres even for modest precision. -/
def ballMinimumEvaluator (R : ℕ) : Evaluator (ballMinimum R) :=
  Mesh.minimumEvaluator R fun P =>
    ⟨P.enclose,fun ε he => ⟨(P.enclose_spec ε he).1,(P.enclose_spec ε he).2.le⟩⟩

end Toromi.Lifetime
