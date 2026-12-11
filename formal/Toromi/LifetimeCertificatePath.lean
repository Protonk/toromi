import Toromi.LifetimeCertificateClient
import Toromi.LifetimeComparisonWeight

namespace Toromi.Lifetime.Certificate
open Sobolev PeriodicStability EndpointConversion GlobalControl SuccessorProcedure Real Set
noncomputable section

def phi (t : ℝ) := (1-t/256)^256
def slope (t : ℝ) := -(1-t/256)^255

namespace UnitTaper

def scaled (U : UnitTaper) (r : ℝ) : State := by
  let a := MildState.packed _ (finite_square_summable 3 U.table) U.legal
  have raw : MildState.raw (r • a) = r • coefficients U.table := by
    rw [OpeningPolynomial.raw_scale,OpeningPolynomial.raw_table]
  refine ⟨r • coefficients U.table, raw ▸ MildState.raw_admissible (r • a), ?_⟩
  have h := (finite_square_summable 5 U.table).mul_left (|r|^2)
  apply h.congr
  intro k
  simp only [profile,Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

def path (U : UnitTaper) (t : ℝ) := U.scaled (phi t)
def defect (U : UnitTaper) (t : ℝ) (k : Lattice) :=
  slope t • coefficients U.table k - vectorField 1 (U.path t).val k
def rate (U : UnitTaper) (t : ℝ) := |slope t+phi t| * (U.s:ℝ) + (phi t)^2*((U.c:ℝ)/sqrt 2)

theorem path_regular (U : UnitTaper) : Continuous (fun t => hilbert3 (U.path t)) := by
  have eq : (fun t => hilbert3 (U.path t)) = fun t => phi t • hilbert3 U.state := by
    funext t
    apply lp.ext
    funext k
    change length k ^ 3 • (phi t • coefficients U.table k) = phi t • length k ^ 3 • coefficients U.table k
    exact smul_comm .. 
  rw [eq]
  unfold phi
  fun_prop

theorem rate_cont (U : UnitTaper) : Continuous U.rate := by unfold rate slope phi; fun_prop

theorem rate_nonneg (U : UnitTaper) (t : ℝ) : 0 ≤ U.rate t := by
  have nonneg (p : Poly) : 0 ≤ (ProducedMode.majorant 0 p : ℝ) :=
    (tsum_nonneg fun k => mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)).trans
      (fourier_majorant 0 p).2
  have hs := nonneg U.table
  have hc := nonneg (Sparse.B U.table U.table)
  rw [U.input_sum] at hs
  rw [U.output_sum] at hc
  unfold rate
  positivity

theorem path_deriv (U : UnitTaper) (t : ℝ) (k : Lattice) :
    HasDerivAt (fun s => (U.path s).val k) (vectorField 1 (U.path t).val k + U.defect t k) t := by
  have dp : HasDerivAt phi (slope t) t := by
    unfold phi slope
    have e := (((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).div_const 256)).pow 256)
    rw [show -((1-t/256)^255) = (256:ℝ)*(1-t/256)^255*(0-1/256) by
      generalize (1-t/256)^255 = D
      ring]
    exact e
  rw [show vectorField 1 (U.path t).val k + U.defect t k = slope t • coefficients U.table k by simp [defect]]
  exact dp.smul_const (coefficients U.table k)

theorem path_price (U : UnitTaper) (t : ℝ) (S : Finset Lattice) :
    (∑ k ∈ S, negativeRow (U.defect t) k) ≤ U.rate t := by
  have h := U.price (phi t) (slope t)
  exact (h.1.sum_le_tsum S (fun _ _ => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))).trans h.2

theorem rate_integral (U : UnitTaper) :
    (∫ t in (0:ℝ)..256, U.rate t) =
      (U.s:ℝ)/257 + (256/513)*((U.c:ℝ)/sqrt 2) := by
  have h := taper_linear_price 255
  norm_num at h
  have w := taper_action (h := 256) (by norm_num) 256 1
  norm_num at w
  unfold rate slope phi
  rw [intervalIntegral.integral_add,intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const]
  · simp only [neg_add_eq_sub] 
    rw [h,w]
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop


theorem path_mass (U : UnitTaper) (t : ℝ) : wiener (U.path t).val = |phi t| * wiener U.state.val := by
  unfold wiener
  rw [←tsum_mul_left]
  apply tsum_congr
  intro k
  change ‖phi t • coefficients U.table k‖ = _
  rw [norm_smul,Real.norm_eq_abs]
  rfl

theorem path_mass_cont (U : UnitTaper) : Continuous (fun t => wiener (U.path t).val) := by
  simp_rw [U.path_mass]
  unfold phi
  fun_prop

theorem multiplier_eq (U : UnitTaper) :
    pathWeight (fun t => wiener (U.path t).val) 256 =
      exp (-(wiener U.state.val)^2 * (256/513)) := by
  have sq (t : ℝ) : (wiener (U.path t).val)^2 = (wiener U.state.val * (1-t/256)^256)^2 := by
    rw [U.path_mass, mul_pow, sq_abs, mul_pow, phi, mul_comm]
  unfold pathWeight
  simp_rw [sq]
  rw [taper_action (by norm_num)]
  norm_num

theorem discounted_price (U : UnitTaper) :
    (∫ t in (0:ℝ)..256, pathWeight (fun s => wiener (U.path s).val) t * U.rate t) ≤
      (U.s:ℝ)/257 + (256/513)*((U.c:ℝ)/sqrt 2) := by
  have c := pathWeight_regular (H := 256) (by norm_num) U.path_mass_cont.continuousOn
  apply le_trans _ U.rate_integral.le
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((c.1.mul U.rate_cont.continuousOn).intervalIntegrable_of_Icc (by norm_num)) (U.rate_cont.intervalIntegrable ..)
  intro t ht
  apply mul_le_of_le_one_left (U.rate_nonneg t)
  have h := pathWeight_antitone (H := 256) U.path_mass_cont.continuousOn
    (show (0:ℝ) ∈ Icc 0 256 by constructor <;> norm_num) ht ht.1
  simpa [pathWeight_zero] using h

theorem path_terminal (U : UnitTaper) : observable (U.path 256) = 1 := by
  have hz : (U.path 256).val = coefficients ([] : Poly) := by
    funext k
    change phi 256 • coefficients U.table k = _
    rw [coefficients_zero ([] : Poly) k rfl]
    norm_num [phi]
  have h := finite_terminal [] (U.path 256) hz (M := 0) (by norm_num [ProducedMode.majorant,ThreeShear.bound]) (by norm_num)
  exact le_antisymm (G_le_one _) (by simpa using h)

end UnitTaper

def scaledCentre := centreTaper.scaled
def path := centreTaper.path
def defect := centreTaper.defect
def rate (t : ℝ) := |slope t+phi t| * (101/50) + (phi t)^2*((401/10000)/sqrt 2)

private theorem centre_rate_eq : centreTaper.rate = rate := by
  funext t
  simp only [UnitTaper.rate, rate, centreTaper, Rat.cast_div, Rat.cast_ofNat]

theorem path_regular : Continuous (fun t => hilbert3 (path t)) := centreTaper.path_regular

theorem rate_cont : Continuous rate := centre_rate_eq ▸ centreTaper.rate_cont

theorem rate_nonneg (t : ℝ) : 0 ≤ rate t := centre_rate_eq ▸ centreTaper.rate_nonneg t

theorem path_deriv (t : ℝ) (k : Lattice) :
    HasDerivAt (fun s => (path s).val k) (vectorField 1 (path t).val k + defect t k) t := centreTaper.path_deriv t k

theorem path_price (t : ℝ) (S : Finset Lattice) :
    (∑ k ∈ S, negativeRow (defect t) k) ≤ rate t := centre_rate_eq ▸ centreTaper.path_price t S

theorem rate_integral :
    (∫ t in (0:ℝ)..256, rate t) =
      (101/50)/257 + (256/513)*((401/10000)/sqrt 2) := by
  simpa only [rate, UnitTaper.rate, centreTaper, Rat.cast_div, Rat.cast_ofNat] using centreTaper.rate_integral

theorem path_mass (t : ℝ) : wiener (path t).val = |phi t| * wiener centreState.val := centreTaper.path_mass t

theorem path_mass_cont : Continuous (fun t => wiener (path t).val) := centreTaper.path_mass_cont

theorem multiplier_lower :
    Real.exp (-((101/50:ℝ)^2 * (256/513))) ≤ pathWeight (fun t => wiener (path t).val) 256 := by
  have hp : profile 0 (coefficients centre) = fun k => ‖coefficients centre k‖ := by funext k; simp [profile]
  have cap := (fourier_majorant 0 centre).2
  rw [hp,centre_rows.2.1] at cap
  norm_num at cap
  change _ ≤ pathWeight (fun t => wiener (centreTaper.path t).val) 256
  rw [centreTaper.multiplier_eq]
  apply exp_le_exp.mpr
  have nn : 0 ≤ wiener centreTaper.state.val := tsum_nonneg (fun _ => norm_nonneg _)
  change wiener centreTaper.state.val ≤ 101/50 at cap
  nlinarith only [pow_le_pow_left₀ nn cap 2]

theorem discounted_price :
    (∫ t in (0:ℝ)..256, pathWeight (fun s => wiener (path s).val) t * rate t) ≤
      (101/50)/257 + (256/513)*((401/10000)/sqrt 2) := by
  simpa only [path, rate, UnitTaper.rate, centreTaper, Rat.cast_div, Rat.cast_ofNat] using centreTaper.discounted_price

theorem path_terminal : observable (path 256) = 1 := centreTaper.path_terminal

end
end Toromi.Lifetime.Certificate
