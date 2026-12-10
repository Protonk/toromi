import Toromi.NextReceiverDiscrepancy

namespace Toromi.NextReceiver
open Sobolev PeriodicStability FixedReceiver SignedObservable CubicReference Finset
open scoped InnerProductSpace
noncomputable section

private abbrev M := modeSum m test

private theorem sym_bound {a b : Field} (ha : squareSummable a) (hb : squareSummable b) :
    |M a b + M b a| ≤ 6*l2 a*l2 b := by
  apply (symmetric_sum m test perpendicular ha hb).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right price (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)

/-- Full quadratic remainder after subtracting the polarization at the opening shear. -/
theorem expansion (v : SuccessorProcedure.State) (t : ℝ) :
    |rate v.val - rate (ref t) - (linear v.val-linear (ref t))| ≤
      6*(l2 (ref t-ref 0)+l2 (v.val-ref t))*l2 (v.val-ref t) := by
  let u := v.val
  let b := ref t
  let a := ref 0
  let e := u-b
  let h := b-a
  have su := square_of_regular v.property.1 v.property.2
  have sb := square_of_regular (reference_admissible t) (reference_regular 5 t)
  have sa := square_of_regular (reference_admissible 0) (reference_regular 5 0)
  have se : squareSummable e := square_of_regular (SuccessorStrong.admissible_sub v.property.1 (reference_admissible t))
    (SuccessorStrong.regular_sub v.property.2 (reference_regular 5 t))
  have sh : squareSummable h := square_of_regular (SuccessorStrong.admissible_sub (reference_admissible t) (reference_admissible 0))
    (SuccessorStrong.regular_sub (reference_regular 5 t) (reference_regular 5 0))
  simp only [rate,linear,Y,projected_sum m test perpendicular v.property.1 v.property.1 v.property.2 v.property.2,
    projected_sum m test perpendicular (reference_admissible _) (reference_admissible _) (reference_regular 5 _) (reference_regular 5 _),
    projected_sum m test perpendicular v.property.1 (reference_admissible _) v.property.2 (reference_regular 5 _),
    projected_sum m test perpendicular (reference_admissible _) v.property.1 (reference_regular 5 _) v.property.2]
  change |M u u-M b b-(M a u+M u a-(M a b+M b a))| ≤ 6*(l2 h+l2 e)*l2 e
  have eqn : M u u-M b b-(M a u+M u a-(M a b+M b a)) = M e e + (M e h+M h e) := by
    dsimp only [e,h,M]
    rw [mode_sub_left m test su sb se,mode_sub_right m test su su sb,mode_sub_right m test sb su sb,mode_sub_right m test se sb sa,mode_sub_left m test su sb sb,mode_sub_left m test su sb sa,
      mode_sub_left m test sb sa se,mode_sub_right m test sb su sb,mode_sub_right m test sa su sb]
    ring
  rw [eqn]
  exact (abs_add_le ..).trans ((add_le_add (mode_absolute m test price _ _ se se).2
    (sym_bound se sh)).trans_eq (by ring))

end
end Toromi.NextReceiver
