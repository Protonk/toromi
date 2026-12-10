import Toromi.Client.CubicBudget
namespace Toromi.CubicAccept
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000
theorem accepted : CubicBudget.valid = true := by decide +kernel
end Toromi.CubicAccept
