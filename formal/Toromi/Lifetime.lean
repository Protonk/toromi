import Toromi.LifetimeThreshold
import Toromi.LifetimeCertificateCalibration
import Toromi.LifetimeCertificateCut
import Toromi.LifetimeCertificateEqual
import Toromi.LifetimeScalingAudit
import Toromi.LifetimeScalingFlow
import Toromi.LifetimeSmoothReduction
import Toromi.LifetimeBallSearch

/-! The public interface for the periodic lifetime observable, reference paths,
rational enclosures, measurement bounds and minimization on closed H⁵ balls. -/

namespace Toromi.Lifetime

/-- Evaluate a named state and a closed-ball minimum through the same rational
interval interface. The name certifies the accuracy of each finite sample. -/
@[macro_inline] def observableEvaluator {a : SuccessorProcedure.State} (name : Name a) :
    Arithmetic.Evaluator (observable a) :=
  ⟨name.enclose,fun ε he => ⟨(name.enclose_spec ε he).1,(name.enclose_spec ε he).2.le⟩⟩

end Toromi.Lifetime
