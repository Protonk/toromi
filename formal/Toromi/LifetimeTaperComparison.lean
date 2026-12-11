import Toromi.LifetimeCertificateCalibration
import Toromi.LifetimeCertificateCut

namespace Toromi.Lifetime.Certificate
open Sobolev PeriodicStability EndpointConversion GlobalControl SuccessorProcedure Finset Real Set
noncomputable section

/-- The second row of the table uses the same taper, with two amplitudes raised to 1/44. -/
def secondTaper : UnitTaper where
  table := axes 2 (1/44) (1/44)
  legal := FiniteEvolution.admissible _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  s := 45/22
  c := 177/1936
  unit_keys := by decide +kernel
  input_sum := by decide +kernel
  diagonal_keys := by decide +kernel
  output_sum := by decide +kernel

private def shellRows (p : Poly) (m s : ℚ) (q : Lattice → ℚ) : Prop :=
  (∀ k ∈ Arithmetic.seats p, (wave k).sq = m ∧ 0 ≤ q k ∧ (coeff p (wave k)).absSq = (q k)^2) ∧
  (∑ k ∈ Arithmetic.seats p, q k) = s

private theorem shellRows_mass {p m s q} (h : shellRows p m s q) :
    minusOne (coefficients p) = (s:ℝ)/sqrt (m:ℝ) := by
  rw [exact_shell_mass p m q h.1, h.2]

private def differenceTable (U : UnitTaper) := Sparse.merge U.table (Sparse.scale (-2) shearTable)

private theorem comparison_distance (U : UnitTaper) (d : ℚ)
    (rows : shellRows (differenceTable U) 1 (2*d) (fun _ => d/2)) :
    minusOne (U.state.val - (shearState 2).val) = 2*(d:ℝ) := by
  have h := shellRows_mass rows
  have field : coefficients (differenceTable U) = U.state.val - (shearState 2).val := by
    rw [differenceTable, OpeningPolynomial.coeff_merge, OpeningPolynomial.coeff_scale]
    change coefficients U.table + ((-2:ℚ):ℝ) • coefficients shearTable =
      coefficients U.table - (2:ℝ) • coefficients shearTable
    norm_num [sub_eq_add_neg]
  simpa only [field, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_one, sqrt_one, div_one] using h

private theorem centre_state : centreTaper.state = centreState := rfl

theorem calibration_distances :
    minusOne (centreState.val - (shearState 2).val) = 2/100 ∧
    minusOne (secondTaper.state.val - (shearState 2).val) = 2/44 := by
  constructor
  · have h := comparison_distance centreTaper (1/100) (by unfold shellRows; decide +kernel)
    simpa only [centre_state, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, mul_one_div] using h
  · have h := comparison_distance secondTaper (1/44) (by unfold shellRows; decide +kernel)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, mul_one_div] using h

theorem second_masses :
    minusOne secondTaper.state.val = 45/22 ∧
    minusOne (bilinear secondTaper.state.val secondTaper.state.val) = (177/1936)/sqrt 2 := by
  have a : shellRows secondTaper.table 1 (45/22) (fun k => if k.1 = 0 then 1/88 else 1) := by
    unfold shellRows; decide +kernel
  have b : shellRows (Sparse.B secondTaper.table secondTaper.table) 2 (177/1936)
      (fun k => if k.1 = 0 then 1/7744 else 1/88) := by unfold shellRows; decide +kernel
  have flow := funext (FiniteEvolution.bilinear secondTaper.table secondTaper.table)
  rw [show bilinear secondTaper.state.val secondTaper.state.val = _ from flow.symm]
  constructor
  · simpa [UnitTaper.state] using shellRows_mass a
  · simpa using shellRows_mass b

/-- On the unit shell the action and inverse-length norms have identical rows. -/
theorem UnitTaper.wiener_eq (U : UnitTaper) : wiener U.state.val = minusOne U.state.val := by
  apply tsum_congr
  intro k
  change ‖coefficients U.table k‖ = (length k)⁻¹ * ‖coefficients U.table k‖
  by_cases h : wave k ∈ U.table.map Mode.k
  · have sq := frequency_sq k
    rw [U.unit_keys _ h] at sq
    norm_cast at sq
    have len : length k = 1 := by nlinarith [show 0 ≤ length k from norm_nonneg _]
    simp [len]
  · simp [coefficients_zero _ _ (coeff_outside _ _ h)]

private theorem taper_bound (U : UnitTaper) (mass : minusOne U.state.val = (U.s:ℝ)) :
    |observable U.state - exp (-((U.s:ℝ)^2*(256/513)))| ≤
      3*((U.s:ℝ)/257 + (256/513)*((U.c:ℝ)/sqrt 2)) := by
  simpa only [U.multiplier_eq, U.wiener_eq, mass, mul_one, neg_mul] using U.segment.bound

-- Taylor's bound is used on a quarter of the exponent; the fourth power restores the physical action.
private def taylor12 (x : ℚ) := ∑ k ∈ range 12, x^k / k.factorial
private def remainder12 (x : ℚ) := |x|^12 * (13 / (Nat.factorial 12 * 12))

private theorem exp_quarter {x lo hi : ℚ} (small : |x| ≤ 1)
    (pos : 0 ≤ taylor12 x - remainder12 x)
    (lower : lo ≤ (taylor12 x - remainder12 x)^4)
    (upper : (taylor12 x + remainder12 x)^4 ≤ hi) :
    (lo:ℝ) ≤ exp (4*(x:ℝ)) ∧ exp (4*(x:ℝ)) ≤ hi := by
  have h := Real.exp_bound (x := (x:ℝ)) (n := 12) (by exact_mod_cast small) (by decide)
  have error : |exp (x:ℝ) - (taylor12 x:ℝ)| ≤ (remainder12 x:ℝ) := by
    simpa only [taylor12, remainder12, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
      Rat.cast_mul, Rat.cast_abs, Rat.cast_ofNat, Nat.reduceSucc, Nat.cast_ofNat] using h
  have endpoints := abs_le.mp error
  have a : (taylor12 x - remainder12 x:ℚ) ≤ exp (x:ℝ) := by push_cast; linarith only [endpoints.1]
  have b : exp (x:ℝ) ≤ (taylor12 x + remainder12 x:ℚ) := by push_cast; linarith only [endpoints.2]
  rw [show exp (4*(x:ℝ)) = exp (x:ℝ)^4 by simpa using Real.exp_nat_mul (x:ℝ) 4]
  constructor
  · exact (by exact_mod_cast lower : (lo:ℝ) ≤ ((taylor12 x - remainder12 x:ℚ):ℝ)^4).trans
      (pow_le_pow_left₀ (by exact_mod_cast pos) a 4)
  · exact (pow_le_pow_left₀ (exp_pos _).le b 4).trans (by exact_mod_cast upper)

private theorem exp_two : (135335283/10^9:ℝ) ≤ exp (-2) ∧ exp (-2:ℝ) ≤ 135335284/10^9 := by
  have h := exp_quarter (x := -1/2) (lo := 135335283/10^9) (hi := 135335284/10^9)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem inverse_sqrt_two : (1:ℝ)/sqrt 2 ≤ 70710679/100000000 := by
  have h : (100000000/70710679:ℝ) ≤ sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  linarith

private theorem shear_bound (u : State) : |observable u - exp (-2)| ≤ 3 * minusOne (u.val - (shearState 2).val) := by
  have h := observable_lipschitz u (shearState 2)
  rw [shear_observable] at h
  norm_num at h
  exact h

/-- Both outward six-decimal enclosures for the centre: first the exact heat shear, then the full taper. -/
theorem centre_comparison :
    observable centreState ∈ Icc (75335/1000000:ℝ) (195336/1000000) ∧
    observable centreState ∈ Icc (64491/1000000:ℝ) (196551/1000000) := by
  have heat := abs_le.mp (shear_bound centreState)
  rw [calibration_distances.1] at heat
  have p := exp_quarter (x := -((101/50)^2*(256/513))/4)
    (lo := 130520757/10^9) (hi := 130520758/10^9)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hs : centreTaper.s = 101/50 := rfl
  have hc : centreTaper.c = 401/10000 := rfl
  have cut := taper_bound centreTaper (by rw [centre_state, hs]; simpa using centre_masses.1)
  rw [centre_state, hs, hc] at cut
  norm_num at p cut
  have bounds := abs_le.mp cut
  have inv := inverse_sqrt_two
  simp only [div_eq_mul_inv, one_mul] at bounds inv
  constructor
  · constructor <;> linarith only [heat.1, heat.2, exp_two.1, exp_two.2]
  · constructor <;> linarith only [bounds.1, bounds.2, p.1, p.2, inv]

/-- The exact-shear comparison clips to zero at 1/44; the taper certifies a positive observable. -/
theorem second_comparison :
    max 0 (exp (-2:ℝ) - 6/44) = 0 ∧
    observable secondTaper.state ∈ Icc (0:ℝ) (271699/1000000) ∧
    observable secondTaper.state ∈ Icc (3292/1000000:ℝ) (244611/1000000) := by
  have heat := abs_le.mp (shear_bound secondTaper.state)
  rw [calibration_distances.2] at heat
  have p := exp_quarter (x := -((45/22)^2*(256/513))/4)
    (lo := 123951578/10^9) (hi := 123951579/10^9)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hs : secondTaper.s = 45/22 := rfl
  have hc : secondTaper.c = 177/1936 := rfl
  have cut := taper_bound secondTaper (by rw [hs]; simpa using second_masses.1)
  rw [hs, hc] at cut
  norm_num at p cut
  have bounds := abs_le.mp cut
  have inv := inverse_sqrt_two
  simp only [div_eq_mul_inv, one_mul] at bounds inv
  refine ⟨max_eq_left (by linarith only [exp_two.2]), ⟨G_nonneg _, ?_⟩, ?_⟩
  · linarith only [heat.2, exp_two.2]
  · constructor <;> linarith only [bounds.1, bounds.2, p.1, p.2, inv]

end
end Toromi.Lifetime.Certificate
