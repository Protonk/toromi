import Toromi.LifetimeNetBounds
import Toromi.LifetimeTrialCode

namespace Toromi.Lifetime.Mesh
open Sobolev Approximation EndpointConversion
section

private def integerInterval (a b : ℤ) : Finset ℤ :=
  (Finset.range (b+1-a).toNat).map
    ⟨fun n : ℕ => a+(n:ℤ),fun _ _ eq => by exact_mod_cast add_left_cancel eq⟩

private def integerCube (n : ℕ) : Finset Lattice :=
  let a := integerInterval (-(n:ℤ)) (n:ℤ)
  a ×ˢ (a ×ˢ a)

@[csimp] private theorem cube_exec : cube = integerCube := rfl

private def constantTable {R N M : ℕ} (c : Code R N M) : Table where
  support := cube N
  rows k j b := TrialCode.polynomial [((c k j b : ℤ) / (M:ℚ))]

@[csimp] theorem table_exec : @table = @constantTable := by
  funext R N M c
  unfold table constantTable
  congr
  funext k j b
  ext i
  change (Polynomial.C _).coeff i = ([_] : List ℚ).toFinsupp i
  cases i <;> simp [List.toFinsupp_apply,List.getD_eq_getElem?_getD]

private def rationalEnergy (P : Table) (t : ℚ) : ℚ :=
  ∑ k ∈ P.keys, (wave k).sq^5 * (coeff (P.snapshot t) (wave k)).absSq

@[csimp] theorem energy5_exec : energy5 = rationalEnergy := rfl

private def acceptedCodes (R N M : ℕ) : Finset (Code R N M) :=
  letI : Fintype ↥(Finset.Icc (-(R*M:ℤ)) (R*M)) :=
    (integerInterval (-(R*M:ℤ)) (R*M)).fintypeCoeSort
  Finset.univ.filter fun c => rationalEnergy (constantTable c) 0 ≤ (R:ℚ)^2

@[csimp] theorem accepted_exec : accepted = acceptedCodes := by
  funext R N M
  apply Finset.ext
  intro c
  simp only [accepted,acceptedCodes,Finset.mem_filter,Finset.mem_univ,true_and,energy5_exec,table_exec]

end
end Toromi.Lifetime.Mesh
