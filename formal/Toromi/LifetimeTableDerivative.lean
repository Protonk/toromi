import Toromi.LifetimeTable
import Mathlib.Algebra.Polynomial.OfFn

namespace Toromi.Lifetime.Approximation
open Polynomial

/-- Build a derivative from finitely many rational coefficients. The zero
polynomial and constant inputs produce the empty coefficient vector. -/
private def derivativeRat (p : Polynomial ℚ) : Polynomial ℚ :=
  ⟨.ofCoeff (List.ofFn (fun i : Fin p.natDegree => p.coeff (i.val+1) * (i.val+1:ℚ))).toFinsupp⟩

private theorem derivativeRat_eq (p : Polynomial ℚ) : derivativeRat p = p.derivative := by
  change Polynomial.ofFn p.natDegree (fun i => p.coeff (i.val+1) * (i.val+1:ℚ)) = p.derivative
  ext n
  rw [coeff_derivative]
  by_cases h : n < p.natDegree
  · simp [h]
  · rw [ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt h),
      coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n+1),zero_mul]

private def Table.derivedRows (P : Table) : Table :=
  ⟨P.support,fun k j b => derivativeRat (P.rows k j b)⟩

@[csimp] private theorem derivative_compiled : Table.derivative = Table.derivedRows := by
  funext P
  simp only [Table.derivative,Table.derivedRows,derivativeRat_eq]

end Toromi.Lifetime.Approximation
