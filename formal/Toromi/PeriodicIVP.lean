import Toromi.MaximalFourier
import Toromi.MildStrongTime
import Toromi.AbsoluteReading

namespace Toromi.PeriodicIVP
open SuccessorProcedure SuccessorBudget JoinedInteraction FixedReceiver Set
noncomputable section

/-- The partial, maximal viscosity-one periodic Fourier IVP, built by
restarting the unforced Duhamel fixed point and gluing its unique overlaps. -/
def flow := MaximalFourier.ivp MildStrongTime.uniform_local

/-- All spatial regularity needed at receipt follows from the packet itself. -/
def state {v : Field} (p : Incoming tau v) : State :=
  ⟨v,p.legal,EndpointConversion.all_orders v p.weightSummable 5⟩

theorem successor {v : Field} (p : Incoming tau v) :
    before (flow.limit (state p)) (2*tau) ∧
    ∀ s ∈ Icc 0 duration,
      s*tau^2/64 ≤ read ((flow.value (state p) s).val key) - Real.exp (-9*s)*read (v key) ∧
      tau^2/10 ≤ pairReading (flow.value (state p) s).val :=
  SameSolution.record_uniform flow (state p) p

def procedure := SameSolution.procedure flow

theorem opposite_absolute {s : ℝ} (hs : s ∈ Icc 0 duration) :
    read ((flow.value (AbsoluteReading.state false) s).val key) < 0 ∧
    0 < read ((flow.value (AbsoluteReading.state true) s).val key) :=
  AbsoluteReading.opposite_absolute flow hs

end
end Toromi.PeriodicIVP
