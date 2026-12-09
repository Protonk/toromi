import Toromi.PhasePair

namespace Toromi.Client
open PhasePair

structure Datum where
  field : Poly
  observation : List (Wave × ℚ)
  acceleration : Poly
  energy : ℚ
  dissipation : ℚ
  cosine : ℚ
  cosineRate : ℚ
  selectedRate : ℚ
  newSine : ℚ
  newSineRate : ℚ
  totalRate : ℚ

/-- Family label belongs to the examiner. Every proposed value is checked. -/
def accepts (positive : Bool) (d : Datum) : Bool :=
  let u := d.field
  let a := d.acceleration
  decide (u = input positive) && isReal u && isSolenoidal u && meanZero u &&
  decide (spectrum u = d.observation) && decide (rhs 1 u = a) &&
  decide (Toromi.energy u = d.energy) && decide (Toromi.dissipation u = d.dissipation) &&
  decide (cosine u = d.cosine) && decide (cosine a = d.cosineRate) &&
  decide (selectedRate u a = d.selectedRate) && decide (newSine u = d.newSine) &&
  decide (newSine a = d.newSineRate) && decide (energyRate u a = d.totalRate)

end Toromi.Client
