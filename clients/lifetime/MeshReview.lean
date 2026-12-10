import Toromi.LifetimeNetExecutable

namespace MeshReview
open Toromi.Lifetime.Mesh

/-- info: true -/
#guard_msgs in
#eval decide ((accepted 0 0 1).card = 1 ∧
  (accepted 0 0 1).sum (fun c => energy5 (table c) 0) = 0)

end MeshReview
