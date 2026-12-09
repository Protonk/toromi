import Toromi.Client.Inputs
import Lean.Util.CollectAxioms

namespace Toromi.Client

set_option maxRecDepth 8192 in
theorem corrupted_minus : accepts false minus = false ∧ accepts true plus = true := by decide +kernel

#print axioms corrupted_minus
open Lean in
run_cmd
  let deps ← collectAxioms ``corrupted_minus
  unless deps.all (fun dep => #[`propext, `Quot.sound, `Classical.choice].contains dep) do
    throwError "unapproved foundation in rejection proof: {deps}"
end Toromi.Client
