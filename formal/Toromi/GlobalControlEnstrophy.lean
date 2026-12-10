import Toromi.GlobalControlMatrix
import Toromi.GlobalControlRelative
import Toromi.GlobalControlStrainHolder
import Toromi.GlobalControlStretch
import Toromi.StrainGeometry
import Toromi.StrainDeterminant

namespace Toromi.GlobalControl
open Real Set Sobolev PeriodicStability SuccessorProcedure TorusSeries StrainField
noncomputable section

/-- Full nonlinear stretching of an arbitrary legal state on the half-period
lattice. The comparison is with its normalized H¹ and H² seminorms. -/
theorem half_period_stretch (v : State) (support : HalfPeriod.supported v.val) :
    |ObservablePairing.mean (fun x => cubicGradient (gradient v.val x))| ≤
      sqrt ((∑' k, inverseFourth k)/27)*sizeAt 1 v.val*(sizeAt 2 v.val)^2 := by
  let G (k : Lattice) := row k (v.val k)
  have density (x : Point) : strainDensity (gradient v.val x) = matrixDensity G x := by
    apply Finset.sum_congr rfl
    intro p _
    obtain ⟨i,j⟩ := p
    rw [synthesis]
  have ltwo := (matrix_l2 G (row_absolute v) (row_real v)).trans (row_l2 v)
  have lfour := matrix_l4 G (show G 0=0 by dsimp [G]; rw [v.property.1.1,row_zero])
    (row_support v support) (row_absolute v) (row_real v) (row_energy v)
  change _ ≤ (∑' k,inverseFourth k)*(∑' k,(length k)^2*‖row k (v.val k)‖^2)^2 at lfour
  rw [row_h1] at lfour
  apply mean_stretch (X := sizeAt 1 v.val) (R := sizeAt 2 v.val) (Z := ∑' k, inverseFourth k)
    (continuous_gradient v) (trace_zero v) (real_gradient v) (mean_det_zero v)
    (sqrt_nonneg _) (tsum_nonneg (fun k => by unfold inverseFourth; positivity))
  · simpa only [density] using ltwo
  · simpa only [density] using lfour

/-- The differential input of the strain comparison follows at each attained
time on the actual maximal flow from the doubled shear. -/
theorem original_strain : StrainEstimate := by
  intro s hs live
  let v := DoubledShear.u s
  obtain ⟨d,dh,eq⟩ := enstrophy_stretch SameSolution.original hs live
  refine ⟨d,dh,?_⟩
  have b := (abs_le.mp (half_period_stretch v (HalfPeriod.original hs live))).1
  change d/2 = -(sizeAt 2 v.val)^2 - ObservablePairing.mean (fun x => cubicGradient (gradient v.val x)) at eq
  change d ≤ -2*(1-sqrt ((∑' k, inverseFourth k)/27)*sizeAt 1 v.val)*(sizeAt 2 v.val)^2
  linarith only [b,eq]

/-- The global original solution has quantitative enstrophy decay and a
uniform integrated Wiener budget, all on the same unforced history. -/
theorem doubled_shear_decay : PeriodicIVP.flow.limit SameSolution.original = none ∧
    ∀ t, 0 ≤ t → (sizeAt 1 (DoubledShear.u t).val)^2 ≤ 3*exp (-t/100) ∧
      (∫ s in 0..t, (wiener (DoubledShear.u s).val)^2) < 90 := original_of_strain original_strain

/-- The comparison for every unsigned fresh receipt follows the time translate
of the actual original solution. The incoming state may have odd vertical modes. -/
theorem fresh_relative_control (v : State) {b : ℝ} (clock : b ∈ Icc 0 CubicReference.endTime)
    (analytic : Summable (EndpointConversion.weighted v.val)) (mass : (∑' k, EndpointConversion.weighted v.val k) ≤ 128)
    (tube : FixedReceiver.l2 (v.val-CubicReference.ref b) ≤ 391*b^4) :
    PeriodicIVP.flow.limit v = none ∧ ∀ T,0≤T →
      minusOne (relativeState v b T).val + (1/20)*(∫ s in 0..T,plusOne (relativeState v b s).val) < 1/20 ∧
      (∫ s in 0..T,wiener (PeriodicIVP.flow.value v s).val^2) < 181 :=
  fresh_relative_of_strain original_strain v clock analytic mass tube

end
end Toromi.GlobalControl
