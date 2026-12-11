import Toromi.GlobalControlTime
import Toromi.LifetimeCertificate
import Toromi.GlobalControlHeatTest

namespace Toromi.Lifetime.Certificate
open Toromi.Sobolev Toromi.PeriodicStability Toromi.EndpointConversion Toromi.GlobalControl
open Toromi.SuccessorProcedure Toromi.CubicReference Finset Real
noncomputable section

def axes (a b c : ℚ) : Poly :=
  [⟨⟨-1,0,0⟩,ThreeShear.realVec 0 (a/2) 0⟩, ⟨⟨0,-1,0⟩,ThreeShear.realVec 0 0 (b/2)⟩,
   ⟨⟨0,0,-1⟩,ThreeShear.realVec (c/2) 0 0⟩, ⟨⟨0,0,1⟩,ThreeShear.realVec (c/2) 0 0⟩,
   ⟨⟨0,1,0⟩,ThreeShear.realVec 0 0 (b/2)⟩, ⟨⟨1,0,0⟩,ThreeShear.realVec 0 (a/2) 0⟩]

def centre := axes 2 (1/100) (1/100)
def mixed := Sparse.B centre centre

theorem centre_legal : admissible (coefficients centre) :=
  FiniteEvolution.admissible _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem centre_rows :
    (∀ k ∈ centre.map Mode.k, k.sq = 1) ∧ ProducedMode.majorant 0 centre = 101/50 ∧
    (∀ k ∈ mixed.map Mode.k, k.sq = 2) ∧ ProducedMode.majorant 0 mixed = 401/10000 ∧
    mixed.length = 12 := by decide +kernel

theorem shell_mass {p : Poly} {m : ℚ} (support : ∀ k ∈ p.map Mode.k, k.sq = m) :
    Summable (negativeRow (coefficients p)) ∧
    (∑' k, negativeRow (coefficients p) k) ≤ (sqrt (m:ℝ))⁻¹*(ProducedMode.majorant 0 p : ℝ) := by
  have eq : negativeRow (coefficients p) = fun k => (sqrt (m:ℝ))⁻¹*‖coefficients p k‖ := by
    funext k
    by_cases h : wave k ∈ p.map Mode.k
    · have hl : length k = sqrt (m:ℝ) := by
        rw [←support _ h,←frequency_sq,sqrt_sq (show 0 ≤ length k from norm_nonneg _)]
      simp only [negativeRow,hl]
    · simp only [negativeRow,coefficients_zero _ _ (coeff_outside _ _ h),norm_zero,mul_zero]
  have mass : Summable (fun k => ‖coefficients p k‖) ∧
      (∑' k, ‖coefficients p k‖) ≤ (ProducedMode.majorant 0 p : ℝ) := by
    have hp : profile 0 (coefficients p) = fun k => ‖coefficients p k‖ := by funext k; simp [profile]
    simpa only [hp] using fourier_majorant 0 p
  rw [eq,tsum_mul_left]
  exact ⟨mass.1.mul_left _,mul_le_mul_of_nonneg_left mass.2 (by positivity)⟩

/-- Lattice sum of the full projected infinite-field bilinear symbol. -/
theorem centre_advection :
    (∑' k, negativeRow (bilinear (coefficients centre) (coefficients centre)) k) ≤
    (401/10000:ℝ)/sqrt 2 := by
  have eq : bilinear (coefficients centre) (coefficients centre) = coefficients mixed :=
    funext (fun k => (FiniteEvolution.bilinear centre centre k).symm)
  rw [eq]
  have h := (shell_mass centre_rows.2.2.1).2
  rw [centre_rows.2.2.2.1] at h
  convert h using 1
  push_cast
  ring

end
end Toromi.Lifetime.Certificate

namespace Toromi.Lifetime.Certificate
open Toromi.Sobolev Toromi.PeriodicStability Toromi.EndpointConversion Toromi.GlobalControl
open Toromi.SuccessorProcedure Toromi.CubicReference Real
noncomputable section

def centreState : State := ⟨coefficients centre, centre_legal, finite_square_summable 5 centre⟩

/-- A finite datum on the unit shell, with the full nonlinear output on the
squared-length-two shell. The two rational majorants price the residual. -/
structure UnitTaper where
  table : Poly
  legal : admissible (coefficients table)
  s : ℚ
  c : ℚ
  unit_keys : ∀ k ∈ table.map Mode.k, k.sq = 1
  input_sum : ProducedMode.majorant 0 table = s
  diagonal_keys : ∀ k ∈ (Sparse.B table table).map Mode.k, k.sq = 2
  output_sum : ProducedMode.majorant 0 (Sparse.B table table) = c

def centreTaper : UnitTaper :=
  ⟨centre, centre_legal, 101/50, 401/10000, centre_rows.1, centre_rows.2.1,
    centre_rows.2.2.1, centre_rows.2.2.2.1⟩

namespace UnitTaper

def state (U : UnitTaper) : State := ⟨coefficients U.table, U.legal, finite_square_summable 5 _⟩

theorem symbol (U : UnitTaper) (r : ℝ) (k : Lattice) :
    vectorField 1 (r • coefficients U.table) k =
      (-r) • coefficients U.table k + r^2 • coefficients (Sparse.B U.table U.table) k := by
  let a := MildState.packed _ (finite_square_summable 3 U.table) U.legal
  have raw : MildState.raw a = coefficients U.table := OpeningPolynomial.raw_table _ _
  have rawr : MildState.raw (r • a) = r • coefficients U.table := by
    rw [OpeningPolynomial.raw_scale,raw]
  have b : bilinear (r • coefficients U.table) (r • coefficients U.table) k =
      r^2 • coefficients (Sparse.B U.table U.table) k := by
    rw [←rawr,←OpeningPolynomial.decode_product]
    simp only [MildState.bounded_product.smul_left,MildState.bounded_product.smul_right,
      map_smul,OpeningPolynomial.decode_product,raw,←FiniteEvolution.bilinear,smul_smul,pow_two]
  rw [vectorField,one_smul,b]
  congr 1
  by_cases mem : wave k ∈ U.table.map Mode.k
  · have hl := frequency_sq k
    rw [U.unit_keys _ mem] at hl
    norm_cast at hl
    simp [PeriodicStability.laplacian,hl]
  · simp [PeriodicStability.laplacian,coefficients_zero _ _ (coeff_outside _ _ mem)]

/-- The actual Fourier residual of any scalar-amplitude path, row by row. -/
theorem residual (U : UnitTaper) (r d : ℝ) (k : Lattice) :
    d • coefficients U.table k - vectorField 1 (r • coefficients U.table) k =
      (d+r) • coefficients U.table k + (-r^2) • coefficients (Sparse.B U.table U.table) k := by
  rw [U.symbol]; module

theorem price (U : UnitTaper) (r d : ℝ) :
    Summable (negativeRow (fun k => d • coefficients U.table k - vectorField 1 (r • coefficients U.table) k)) ∧
    minusOne (fun k => d • coefficients U.table k - vectorField 1 (r • coefficients U.table) k) ≤
      |d+r| *(U.s:ℝ) + r^2*((U.c:ℝ)/sqrt 2) := by
  have u := shell_mass U.unit_keys
  have v := shell_mass U.diagonal_keys
  rw [U.input_sum] at u
  rw [U.output_sum] at v
  norm_num at u v
  let A := |d+r|
  let B := r^2
  have bound (k : Lattice) : negativeRow
      (fun k => d • coefficients U.table k - vectorField 1 (r • coefficients U.table) k) k ≤
      A * negativeRow (coefficients U.table) k + B * negativeRow (coefficients (Sparse.B U.table U.table)) k := by
    simp only [negativeRow,U.residual]
    have e := mul_le_mul_of_nonneg_left (norm_add_le ((d+r) • coefficients U.table k)
      ((-r^2) • coefficients (Sparse.B U.table U.table) k)) (inv_nonneg.mpr (norm_nonneg _ : 0 ≤ length k))
    simp only [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (sq_nonneg r)] at e
    apply e.trans_eq
    dsimp [A,B,length]; ring
  have sums := (u.1.mul_left A).add (v.1.mul_left B)
  have lhs := Summable.of_nonneg_of_le
    (fun k => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) bound sums
  refine ⟨lhs, ?_⟩
  have ss := lhs.tsum_le_tsum bound sums
  rw [(u.1.mul_left A).tsum_add (v.1.mul_left B),tsum_mul_left,tsum_mul_left] at ss
  apply ss.trans
  apply add_le_add (mul_le_mul_of_nonneg_left u.2 (abs_nonneg _))
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg r)
  simpa only [div_eq_mul_inv, mul_comm] using v.2

end UnitTaper

theorem centre_symbol (r : ℝ) (k : Lattice) :
    vectorField 1 (r • coefficients centre) k =
      (-r) • coefficients centre k + r^2 • coefficients mixed k := centreTaper.symbol r k

theorem centre_residual (r d : ℝ) (k : Lattice) :
    d • coefficients centre k - vectorField 1 (r • coefficients centre) k =
      (d+r) • coefficients centre k + (-r^2) • coefficients mixed k := centreTaper.residual r d k

theorem centre_price (r d : ℝ) :
    Summable (negativeRow (fun k => d • coefficients centre k - vectorField 1 (r • coefficients centre) k)) ∧
    minusOne (fun k => d • coefficients centre k - vectorField 1 (r • coefficients centre) k) ≤
      |d+r| *(101/50) + r^2*((401/10000)/sqrt 2) := by
  simpa only [centreTaper, Rat.cast_div, Rat.cast_ofNat] using centreTaper.price r d

end
end Toromi.Lifetime.Certificate
