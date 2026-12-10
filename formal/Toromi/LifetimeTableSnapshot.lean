import Toromi.LifetimeTableState
import Toromi.LifetimeTableRat

namespace Toromi.Lifetime.Approximation
open Sobolev PeriodicStability SuccessorProcedure
noncomputable section

/-- The finite signed rational Fourier input at a rational physical clock. -/
def Table.snapshot (P : Table) (r : ℚ) : Poly :=
  P.keys.toList.map fun k => ⟨EndpointConversion.wave k,P.readRat r k⟩

theorem Table.snapshot_coefficients (P : Table) (r : ℚ) :
    EndpointConversion.coefficients (P.snapshot r) = P.read (r:ℝ) := by
  classical
  funext k
  let row (l : Lattice) : Mode := ⟨EndpointConversion.wave l,P.readRat r l⟩
  have aux (L : List Lattice) (hl : L.Nodup) :
      EndpointConversion.coefficients (L.map row) k = if k ∈ L then P.read (r:ℝ) k else 0 := by
    induction L with
    | nil => exact EndpointConversion.coefficients_zero [] k rfl
    | cons i rest ih =>
      simp only [List.map_cons,EndpointConversion.coefficients_cons,List.mem_cons]
      change (if k = i then EndpointConversion.packed (P.readRat r i) + _ else _) = _
      rw [ih (List.nodup_cons.mp hl).2,P.read_rat]
      by_cases h : k = i
      · subst k; simp [(List.nodup_cons.mp hl).1]
      · simp [h]
  have eq := aux P.keys.toList (Finset.nodup_toList P.keys)
  change EndpointConversion.coefficients (P.keys.toList.map row) k = _
  rw [eq]
  simp only [Finset.mem_toList]
  by_cases h : k ∈ P.keys
  · simp [h]
  · simp [h,P.zero_off h]

end
end Toromi.Lifetime.Approximation
