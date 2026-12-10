import Toromi.Client.CubicBudget
namespace Toromi.CubicReject
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000
theorem rejected : CubicBudget.valid = false := by decide +kernel
end Toromi.CubicReject
