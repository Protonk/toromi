import Toromi.PeriodicIVP
import Toromi.OpeningError
import Toromi.OpeningWeight
import Toromi.FlipDiagnostic
import Toromi.TorusMomentum
import Toromi.TorusExtraction
import Toromi.TorusParseval
import Toromi.TorusSmooth

namespace Toromi.DoubledShear
open Sobolev FixedReceiver SuccessorBudget SuccessorProcedure JoinedInteraction SameSolution
open PeriodicIVP PeriodicStability TorusSeries Set
noncomputable section

/-- This is one partial maximal solution from the original six signed rows. -/
def u (t : ℝ) := flow.value original t
def velocityAt (t : ℝ) := velocity (u t).val
def pressureAt (t : ℝ) := series (TorusPressure.pressure (u t).val)

theorem exponential {t : ℝ} (ht : t ∈ Icc 0 (3*tau)) :
    Summable (EndpointConversion.weighted (u t).val) ∧
    (∑' k, EndpointConversion.weighted (u t).val k) ≤ 32 :=
  (OpeningWeight.original_through_three flow).2 t ht

theorem spatial_smooth {t : ℝ} (ht : t ∈ Icc 0 (3*tau)) (j : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (velocityAt t j) :=
  TorusSmooth.velocity (u t).property.1.1 (exponential ht).1 j

theorem interval : before (flow.limit original) (3*tau) ∧ Incoming tau (u tau).val ∧
    ∀ s ∈ Icc 0 duration,
      s*tau^2/64 ≤ read ((u (tau+s)).val key) - Real.exp (-9*s)*read ((u tau).val key) ∧
      tau^2/10 ≤ pairReading (u (tau+s)).val := by
  obtain ⟨life,weighted⟩ := OpeningWeight.original_interval flow
  have entry := weighted tau (by norm_num [tau])
  exact original_solution flow life entry.1 entry.2 (OpeningError.original_l2 flow life)

/-- The fresh verifier starts from the original fluid value. At each paid time
the two domains contain that time, the full fields agree, and both errors are paid. -/
theorem handoff {s : ℝ} (hs : s ∈ Icc 0 (2*tau)) :
    flow.value (u tau) s = u (tau+s) ∧
    distance2 (u (tau+s)).val ≤ l2Radius s ∧ distance3 (u (tau+s)).val ≤ h3Radius s := by
  have packet := interval.2.1
  let P := SameSolution.laws flow
  have initial3 : distance3 (u tau).val ≤ h3Radius 0 := by simpa [h3Radius] using packet.h3Bound
  have initial2 : distance2 (u tau).val ≤ l2Radius 0 := by simpa [l2Radius] using packet.l2Bound
  have window : 0+s ≤ 2*tau := by simpa using hs.2
  have fresh := through_horizon P (u tau) le_rfl window initial3
  have same := MaximalFourier.restart_agrees MildStrongTime.uniform_local original
    (show 0 ≤ tau by norm_num [tau]) hs.1 (fun m hm => (show tau+s ≤ 3*tau by linarith [hs.2]).trans_lt
      (interval.1 m hm)) fresh
  change flow.value (u tau) s = u (tau+s) at same
  refine ⟨same,?_,?_⟩
  · rw [←same]
    simpa only [P,SameSolution.laws,zero_add] using prefix2 P (u tau) le_rfl hs.1 window fresh initial2
  · rw [←same]
    simpa only [P,SameSolution.laws,zero_add] using prefix3 P (u tau) le_rfl hs.1 window fresh initial3

/-- The paid error measured by normalized spatial integration of the
actual velocity minus the published reference. -/
theorem spatial_error {s : ℝ} (hs : s ∈ Icc 0 (2*tau)) :
    TorusParseval.spatialSquare (fun j x => velocityAt (tau+s) j x -
      velocity JoinedInteraction.center j x) ≤ (l2Radius s)^2 := by
  let a := (u (tau+s)).val
  have ha := (OpeningWeight.sobolev_fourier 0 a (u (tau+s)).property.1.1
    (lower_order (u (tau+s)).property.1.1 (by decide) (u (tau+s)).property.2)).1
  have realPair := (SuccessorStrong.admissible_sub (u (tau+s)).property.1
    FiniteEvolution.reference_admissible).2.1
  change TorusParseval.spatialSquare (fun j x => velocity a j x - velocity JoinedInteraction.center j x) ≤ _
  rw [TorusParseval.difference a JoinedInteraction.center realPair ha
    (EndpointConversion.fourier_majorant 0 ProducedMode.reference).1]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (handoff hs).2.1 2

theorem signed_rates {s : ℝ} (hs : s ∈ Icc 0 duration) :
    let a := (u (tau+s)).val
    tau^2/32 ≤ read (bilinear a a key) ∧
    read (bilinear (FlipDiagnostic.flip a) (FlipDiagnostic.flip a) key) ≤ -(tau^2/32) := by
  have room : s ∈ Icc 0 (2*tau) := ⟨hs.1,hs.2.trans (by norm_num [duration,tau])⟩
  have near := (handoff room).2.1.trans (l2_margin hs.2)
  exact FlipDiagnostic.opposite_rates (u (tau+s)).property.1 (u (tau+s)).property.2 near

theorem original_velocity (x y z : ℝ) :
    velocityAt 0 0 (TorusExtraction.point x y z) = Real.cos (2*z) ∧
    velocityAt 0 1 (TorusExtraction.point x y z) = Real.cos x ∧
    velocityAt 0 2 (TorusExtraction.point x y z) = Real.cos y := by
  have rows : original.val = EndpointConversion.coefficients (ThreeShear.input 2) := rfl
  simpa only [velocityAt,u,flow.initial,rows] using TorusExtraction.original_velocity x y z

theorem momentum {t : ℝ} (ht : t ∈ Icc 0 (3*tau)) (j : Fin 3) (x : Point) :
    HasDerivWithinAt (fun s => velocityAt s j x)
      ((∑ i, dx i (dx i (velocityAt t j)) x) - (∑ i, velocityAt t i x * dx i (velocityAt t j) x) -
        dx j (pressureAt t) x) (Ici t) t :=
  TorusMomentum.momentum flow original ht.1 (fun m hm => ht.2.trans_lt (interval.1 m hm)) j x

def coefficient (t : ℝ) (j : Fin 3) (k : Lattice) := Interpretation.fourierCoeff
  (fun x y z => velocityAt t j (TorusExtraction.point x y z)) (EndpointConversion.wave k)
def observed (t : ℝ) := (coefficient t 1 key - coefficient t 2 key).im

theorem coefficient_eq (t : ℝ) (j : Fin 3) (k : Lattice) : coefficient t j k = (u t).val k j :=
  TorusExtraction.extract_velocity _ (OpeningWeight.sobolev_fourier 0 _ (u t).property.1.1
    (lower_order (u t).property.1.1 (by decide) (u t).property.2)).1 k j

theorem physical_conditions (t : ℝ) (j i : Fin 3) (x : Point) :
    (velocityAt t j x).im = 0 ∧ velocityAt t j (line x i (2*Real.pi)) = velocityAt t j x ∧
    (∑ n, dx n (velocityAt t n) x) = 0 ∧ coefficient t j 0 = 0 ∧ (pressureAt t x).im = 0 ∧
    pressureAt t (line x i (2*Real.pi)) = pressureAt t x := by
  exact ⟨TorusCalculus.real_velocity _ (u t).property.1 j x,series_period _ x i,
    TorusCalculus.divergence _ (u t).property.1 (u t).property.2 x,by rw [coefficient_eq,(u t).property.1.1]; rfl,
    TorusPressure.pressure_real (u t).property.1 (u t).property.2 x,series_period _ x i⟩

private theorem opening_ref (t : ℝ) : (OpeningPolynomial.ref t produced 2).re = t^2/8 := by
  have values : coeff OpeningPolynomial.A ProducedMode.produced = Vec.zero ∧
      coeff OpeningPolynomial.D ProducedMode.produced = Vec.zero ∧
      (coeff OpeningPolynomial.H ProducedMode.produced).z.re = 1/8 := by decide +kernel
  have ha := EndpointConversion.coefficients_zero _ produced values.1
  have hd := EndpointConversion.coefficients_zero _ produced values.2.1
  have hh : ((EndpointConversion.coefficients OpeningPolynomial.H produced) 2).re = (1/8:ℝ) := by
    change (((coeff OpeningPolynomial.H ProducedMode.produced).z.re : ℚ) : ℝ) = _
    rw [values.2.2]
    norm_num
  change ((EndpointConversion.coefficients OpeningPolynomial.A produced +
    t • EndpointConversion.coefficients OpeningPolynomial.D produced +
    t^2 • EndpointConversion.coefficients OpeningPolynomial.H produced) 2).re = _
  rw [ha,hd,smul_zero,zero_add,zero_add]
  change ((((t^2 : ℝ) : ℂ) * (EndpointConversion.coefficients OpeningPolynomial.H produced 2)).re) = _
  rw [Complex.re_ofReal_mul,hh]
  ring

theorem first_receiver {t : ℝ} (ht : t ∈ Icc 0 tau) : t^2/16 ≤ (coefficient t 2 produced).re := by
  have time : t ≤ 3*tau := by linarith [ht.2,show 0 ≤ tau by norm_num [tau]]
  have energy := OpeningError.prefix_l2 flow ht (fun m hm => time.trans_lt (interval.1 m hm))
  let a := (u t).val-OpeningPolynomial.ref t
  have legal := SuccessorStrong.regular_sub (lower_order (u t).property.1.1 (by decide : 0 ≤ 5) (u t).property.2)
    (OpeningPolynomial.reference_regular 0 t)
  have square : squareSummable a := by simpa only [a,squareSummable,regular,profile,pow_zero,one_mul] using legal
  have budget := (Complex.abs_re_le_norm (a produced 2)).trans ((PiLp.norm_apply_le (a produced) 2).trans
    ((coefficient_le a square produced).trans energy))
  change |((u t).val produced 2).re - (OpeningPolynomial.ref t produced 2).re| ≤ _ at budget
  rw [coefficient_eq]
  rw [opening_ref] at budget
  have spend := mul_le_mul_of_nonneg_right ht.2 (sq_nonneg t)
  norm_num [tau] at spend
  nlinarith only [abs_le.mp budget,spend]

/-- The public heat-relative claim uses three normalized period integrals of
the actual velocity. No IVP, enclosure, slope law or output is a hypothesis. -/
theorem receiver {s : ℝ} (pos : 0 < s) (within : s ≤ duration) :
    0 < s*tau^2/64 ∧ s*tau^2/64 ≤ observed (tau+s) - Real.exp (-9*s)*observed tau := by
  have posTau : 0 < tau := by norm_num [tau]
  refine ⟨div_pos (mul_pos pos (pow_pos posTau 2)) (by norm_num),?_⟩
  have gain := (interval.2.2 s ⟨pos.le,within⟩).1
  simpa only [observed,coefficient_eq,Complex.sub_im,FixedReceiver.read] using gain

end
end Toromi.DoubledShear
