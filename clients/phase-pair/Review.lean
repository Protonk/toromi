import Toromi.Client.Inputs
import Toromi.Records

namespace Toromi.Client
open PhasePair Records

set_option maxRecDepth 8192 in
theorem certificate_ok : accepts false minus = true ∧ accepts true plus = true := by decide +kernel

def ask (b : Bool) (_ : Unit) : ℚ := selectedRate (input b) (rhs 1 (input b))

set_option maxRecDepth 8192 in
theorem lookup_trial :
    lookup [false, true] (fun b => spectrum (input b)) ask (spectrum (input false)) () = .ambiguous ∧
    (∀ b : Bool, lookup [false, true] (fun b => (spectrum (input b), b)) ask (spectrum (input b), b) () =
      .value (if b then -3 else 1)) ∧
    lookup [false, true] (fun b => spectrum (input b)) ask [] () = .unattained := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · intro b; cases b <;> decide +kernel
  · decide +kernel

def flipMachine : Machine Bool := ⟨[false, true], Bool.not, by intro s _; cases s <;> decide⟩
theorem update_trial :
    updateTest flipMachine (fun _ => ()) (fun _ => ()) = true ∧
    updateTest flipMachine (fun _ => ()) id = false := by decide +kernel

theorem projection_trial :
    leray sumKey ⟨⟨1, 0⟩, .zero, .zero⟩ = ⟨⟨1/2, 0⟩, ⟨-1/2, 0⟩, .zero⟩ ∧
    advect ⟨ey, ⟨⟨0, 1⟩, .zero, .zero⟩⟩ ⟨ex, ⟨.zero, .zero, ⟨1, 0⟩⟩⟩ =
      ⟨.zero, .zero, ⟨1, 0⟩⟩ := by decide +kernel

end Toromi.Client
