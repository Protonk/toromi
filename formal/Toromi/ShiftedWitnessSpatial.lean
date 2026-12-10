import Toromi.ShiftedWitnessMotion
import Toromi.TorusParseval

namespace Toromi.NextWitness.Shifted
open Sobolev PeriodicStability CubicReference FixedReceiver SuccessorProcedure SuccessorBudget Set
open scoped InnerProductSpace
noncomputable section

private abbrev Space := EuclideanSpace ℝ (Fin 3)

private def phase (k : Lattice) : Space →L[ℝ] ℂ :=
  Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ (vector k)))

private theorem phase_exp (k : Lattice) (x : Space) :
    Complex.exp (phase k x) = TorusSeries.character k (fun j => x j) := by
  have eq : inner ℝ (vector k) x = TorusSeries.angle k (fun j => x j) := by
    simp [PiLp.inner_apply,RCLike.inner_apply,TorusSeries.angle,mul_comm]
  change Complex.exp (Complex.I * ((inner ℝ (vector k) x : ℝ):ℂ)) = _
  rw [eq]; rfl

private def harmonic (a : Coeffs) (k : Lattice) (x : Space) : CVec := Complex.exp (phase k x) • a k

/-- The synthesized vector velocity on the universal cover of the periodic box. -/
def physicalField (a : Coeffs) (x : EuclideanSpace ℝ (Fin 3)) : CVec := ∑' k, harmonic a k x

private theorem harmonic_sum {a : Coeffs} (a0 : Summable (profile 0 a)) (x : Space) :
    Summable (fun k => harmonic a k x) := by
  apply Summable.of_norm
  have eq : profile 0 a = fun k => ‖a k‖ := by funext k; simp [profile]
  simpa only [harmonic,norm_smul,phase_exp,TorusSeries.unit,one_mul,eq] using a0

theorem physical_component {a : Coeffs} (a0 : Summable (profile 0 a)) (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    physicalField a x j = TorusSeries.velocity a j (fun i => x i) := by
  have proj := (EuclideanSpace.proj (𝕜 := ℂ) j).map_tsum (harmonic_sum a0 x)
  change physicalField a x j = ∑' k, harmonic a k x j at proj
  simpa only [harmonic,phase_exp,PiLp.smul_apply,smul_eq_mul,TorusSeries.velocity,TorusSeries.series] using proj

/-- The Fourier gradient majorant controls the pointwise Euclidean operator norm
of the actual spatial derivative, including when the synthesized field vanishes. -/
theorem spatial_gradient_of_fourier {a : Coeffs} (a0 : Summable (profile 0 a)) (a1 : Summable (profile 1 a))
    (x : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ (physicalField a) x ∧ ‖fderiv ℝ (physicalField a) x‖ ≤ ∑' k, profile 1 a k := by
  let D (k : Lattice) (y : Space) := fderiv ℝ (harmonic a k) y
  have diff (k : Lattice) (y : Space) : DifferentiableAt ℝ (harmonic a k) y :=
    (((phase k).hasFDerivAt (x := y)).cexp.smul_const (a k)).differentiableAt
  have dom (k : Lattice) (y : Space) : ‖D k y‖ ≤ profile 1 a k := by
    have d := ((phase k).hasFDerivAt (x := y)).cexp.smul_const (a k)
    change ‖fderiv ℝ (fun z => Complex.exp (phase k z) • a k) y‖ ≤ _
    rw [d.fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
    intro z
    have p : ‖phase k z‖ ≤ length k * ‖z‖ := by
      change ‖Complex.I * ((inner ℝ (vector k) z : ℝ):ℂ)‖ ≤ _
      rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real]
      exact norm_inner_le_norm _ _
    rw [ContinuousLinearMap.smulRight_apply,norm_smul,smul_apply,norm_smul,phase_exp,TorusSeries.unit,one_mul]
    simpa only [profile,length,pow_one,mul_right_comm] using mul_le_mul_of_nonneg_right p (norm_nonneg (a k))
  have d := hasFDerivAt_tsum a1 (fun k y => (diff k y).hasFDerivAt) dom (harmonic_sum a0 0) x
  change HasFDerivAt (physicalField a) (∑' k, D k x) x at d
  have summ := Summable.of_nonneg_of_le (fun k => norm_nonneg (D k x)) (fun k => dom k x) a1
  exact ⟨d.differentiableAt,d.fderiv ▸ (norm_tsum_le_tsum_norm summ).trans (summ.tsum_le_tsum (fun k => dom k x) a1)⟩

theorem physical_gradient (b : Bool) {t : ℝ} (ht : t ∈ Icc 0 endTime) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖fderiv ℝ (physicalField (field b t)) x‖ ≤ 6 :=
  (spatial_gradient_of_fourier (OpeningWeight.sobolev_fourier 0 _ (legal b t).1 (reg b 2 t)).1
    (gradient b ht).1 x).2.trans (gradient b ht).2

theorem physical_perturbation_gradient (b : Bool) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖fderiv ℝ (physicalField (EndpointConversion.coefficients (correction b))) x‖ ≤ 3 :=
  (spatial_gradient_of_fourier (EndpointConversion.fourier_majorant 0 (correction b)).1
    (EndpointConversion.fourier_majorant 1 (correction b)).1 x).2.trans (perturbation_sizes b).2.2

/-- Normalized spatial error for the shifted witness, with both real conjugate keys. -/
theorem spatial_motion (b : Bool) {s : ℝ} (hs : s ∈ Icc 0 duration) :
    TorusParseval.spatialSquare (fun j x => TorusSeries.velocity (PeriodicIVP.flow.value (state b) s).val j x
      - TorusSeries.velocity (field b (tau+s)) j x) ≤ (1728*tau^6)^2 := by
  let u := PeriodicIVP.flow.value (state b) s
  have hu := (OpeningWeight.sobolev_fourier 0 u.val u.property.1.1 (lower_order u.property.1.1 (by decide) u.property.2)).1
  have hW := (OpeningWeight.sobolev_fourier 0 _ (legal b (tau+s)).1 (reg b 2 (tau+s))).1
  have realPair := (SuccessorStrong.admissible_sub u.property.1 (legal b (tau+s))).2.1
  rw [TorusParseval.difference _ _ realPair hu hW]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (motion b hs) 2

end
end Toromi.NextWitness.Shifted
