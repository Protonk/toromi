import Toromi.LifetimeTableState
import Toromi.LifetimeTableRat

namespace Toromi.Lifetime.Approximation
open Sobolev PeriodicStability SuccessorProcedure
section

private def keyLe (a b : Lattice) := Encodable.encode a ≤ Encodable.encode b

private instance : DecidableRel keyLe := fun a b => inferInstanceAs (Decidable (Encodable.encode a ≤ Encodable.encode b))
private instance : Std.Total keyLe := ⟨fun a b => le_total (Encodable.encode a) (Encodable.encode b)⟩
private instance : Std.Antisymm keyLe := ⟨fun _ _ h₁ h₂ => Encodable.encode_injective (le_antisymm h₁ h₂)⟩
private instance : IsTrans Lattice keyLe := ⟨fun _ _ _ h₁ h₂ => le_trans h₁ h₂⟩

private def orderedKeys (P : Table) : List Lattice := P.keys.sort keyLe

private theorem orderedKeys_nodup (P : Table) : (orderedKeys P).Nodup := Finset.sort_nodup _ _

private theorem mem_orderedKeys (P : Table) (k : Lattice) : k ∈ orderedKeys P ↔ k ∈ P.keys := Finset.mem_sort _

/-- The finite signed rational Fourier input at a rational physical clock. -/
def Table.snapshot (P : Table) (r : ℚ) : Poly :=
  (orderedKeys P).map fun k => ⟨EndpointConversion.wave k,P.readRat r k⟩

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
  have eq := aux (orderedKeys P) (orderedKeys_nodup P)
  change EndpointConversion.coefficients ((orderedKeys P).map row) k = _
  rw [eq]
  simp only [mem_orderedKeys]
  by_cases h : k ∈ P.keys
  · simp [h]
  · simp [h,P.zero_off h]

end
end Toromi.Lifetime.Approximation
