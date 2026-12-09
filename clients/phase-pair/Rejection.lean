import Toromi.Client.Inputs

namespace Toromi.Client

set_option maxRecDepth 8192 in
theorem corrupted_minus : accepts false minus = false ∧ accepts true plus = true := by decide +kernel

end Toromi.Client
