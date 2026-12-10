import Toromi.LifetimeGlobal
import Toromi.LifetimeComparisonEnclosure
import Toromi.LifetimeCertificateCut

namespace Toromi.Client.LifetimeReview
open Lifetime SuccessorProcedure PeriodicStability GlobalControl Set
noncomputable section

/-- The endpoint belongs to the partial maximal flow. -/
theorem lifetime_criterion (a : State) :
    observable a = 0 ↔ ∃ m, PeriodicIVP.flow.limit a = some m :=
  observable_zero_iff_breakdown a

/-- Consumer contract: no lifespan or approximation hypothesis on a. -/
theorem price (a : State) (v : ℝ → State) (ρ : ℝ → Coeffs) (r : ℝ → ℝ)
    {H : ℝ} (hH : 0 ≤ H) (cv : ContinuousOn (fun t => hilbert3 (v t)) (Icc 0 H))
    (cr : ContinuousOn r (Icc 0 H)) (hr : ∀ t ∈ Icc 0 H, 0 ≤ r t)
    (dv : ∀ t ∈ Ico 0 H, ∀ k, HasDerivWithinAt (fun s => (v s).val k)
      (vectorField 1 (v t).val k + ρ t k) (Ici t) t)
    (rows : ∀ t ∈ Ico 0 H, ∀ S : Finset Sobolev.Lattice,
      (∑ k ∈ S, negativeRow (ρ t) k) ≤ r t) :
    let p := pathWeight (fun t => wiener (v t).val)
    let C := 3*minusOne (a.val-(v 0).val) + 3*∫ t in 0..H, p t*r t
    |observable a-p H*observable (v H)| ≤ C ∧
      observable a ∈ Icc (max 0 (p H*(1-3*minusOne (v H).val)-C)) (min 1 (p H+C)) := by
  intro p C
  have seg := observable_residual a v ρ r hH cv cr hr dv rows
  exact ⟨seg,observable_enclosure a (v H) (pathWeight_pos _ _).le seg⟩

theorem zero_defect (a b : State) :
    |observable a-observable b| ≤ 3*minusOne (a.val-b.val) := observable_lipschitz a b

theorem neighbouring_shears (a : State) :
    minusOne (a.val-Lifetime.Certificate.centreState.val) < 1/50 → PeriodicIVP.flow.limit a = none :=
  Lifetime.Certificate.centre_ball_global a

end
end Toromi.Client.LifetimeReview

namespace Toromi.Client.LifetimeReview
open Lifetime Lifetime.Certificate

example : observable (heatShear 0) = Real.exp (-(1:ℝ)/2) := heat_actual

end Toromi.Client.LifetimeReview
