import Toromi.LifetimeSearchComplete

namespace SearchReview
open Toromi.Lifetime Toromi.Lifetime.Approximation Toromi.GlobalControl

private def emptyTable : Table := TrialCode.decode []

/-- Every sample of this name is the same exact zero Fourier polynomial. -/
private def zeroName : Name (emptyTable.state 0) where
  sample _ := emptyTable
  error n := by
    change minusOne (emptyTable.read 0 - emptyTable.read 0) ≤ _
    simp [minusOne,negativeRow]
    positivity

private def finiteBox := emptyTable.enclose (1/8) (by norm_num)
private def namedBox := zeroName.enclose (1/8) (by norm_num)

#eval (finiteBox,namedBox)
#guard 0 < finiteBox.lo ∧ finiteBox.lo ≤ 1 ∧ 1 ≤ finiteBox.hi ∧ finiteBox.width < 1/8
#guard 0 < namedBox.lo ∧ namedBox.lo ≤ 1 ∧ namedBox.hi = 1 ∧ namedBox.width < 1/8

end SearchReview
