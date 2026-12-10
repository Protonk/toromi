import Toromi.LifetimeCertificateClient
import Toromi.LifetimeComparisonWeight

namespace Toromi.Lifetime.Certificate
open Sobolev PeriodicStability EndpointConversion GlobalControl SuccessorProcedure Real Set
noncomputable section

def scaledCentre (r : ℝ) : State := by
  let a := MildState.packed _ (finite_square_summable 3 centre) centre_legal
  have raw : MildState.raw (r • a) = r • coefficients centre := by
    rw [OpeningPolynomial.raw_scale,OpeningPolynomial.raw_table]
  refine ⟨r • coefficients centre, raw ▸ MildState.raw_admissible (r • a), ?_⟩
  have h := (finite_square_summable 5 centre).mul_left (|r|^2)
  apply h.congr
  intro k
  simp only [profile,Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

def phi (t : ℝ) := (1-t/256)^256
def slope (t : ℝ) := -(1-t/256)^255
def path (t : ℝ) := scaledCentre (phi t)
def defect (t : ℝ) (k : Lattice) :=
  slope t • coefficients centre k - vectorField 1 (path t).val k
def rate (t : ℝ) := |slope t+phi t| * (101/50) + (phi t)^2*((401/10000)/sqrt 2)

theorem path_regular : Continuous (fun t => hilbert3 (path t)) := by
  have eq : (fun t => hilbert3 (path t)) = fun t => phi t • hilbert3 centreState := by
    funext t
    apply lp.ext
    funext k
    change length k ^ 3 • (phi t • coefficients centre k) = phi t • length k ^ 3 • coefficients centre k
    exact smul_comm .. 
  rw [eq]
  unfold phi
  fun_prop

theorem rate_cont : Continuous rate := by unfold rate slope phi; fun_prop

theorem rate_nonneg (t : ℝ) : 0 ≤ rate t := by unfold rate; positivity

theorem path_deriv (t : ℝ) (k : Lattice) :
    HasDerivAt (fun s => (path s).val k) (vectorField 1 (path t).val k + defect t k) t := by
  have dp : HasDerivAt phi (slope t) t := by
    unfold phi slope
    have e := (((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).div_const 256)).pow 256)
    rw [show -((1-t/256)^255) = (256:ℝ)*(1-t/256)^255*(0-1/256) by
      generalize (1-t/256)^255 = D
      ring]
    exact e
  rw [show vectorField 1 (path t).val k + defect t k = slope t • coefficients centre k by simp [defect]]
  exact dp.smul_const (coefficients centre k)

theorem path_price (t : ℝ) (S : Finset Lattice) :
    (∑ k ∈ S, negativeRow (defect t) k) ≤ rate t := by
  have h := centre_price (phi t) (slope t)
  exact (h.1.sum_le_tsum S (fun _ _ => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))).trans h.2

theorem rate_integral :
    (∫ t in (0:ℝ)..256, rate t) =
      (101/50)/257 + (256/513)*((401/10000)/sqrt 2) := by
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

end
end Toromi.Lifetime.Certificate

namespace Toromi.Lifetime.Certificate
open Sobolev PeriodicStability EndpointConversion GlobalControl SuccessorProcedure Real Set
noncomputable section

theorem path_mass (t : ℝ) : wiener (path t).val = |phi t| * wiener centreState.val := by
  unfold wiener
  rw [←tsum_mul_left]
  apply tsum_congr
  intro k
  change ‖phi t • coefficients centre k‖ = _
  rw [norm_smul,Real.norm_eq_abs]
  rfl

theorem path_mass_cont : Continuous (fun t => wiener (path t).val) := by
  simp_rw [path_mass]
  unfold phi
  fun_prop

theorem multiplier_lower :
    Real.exp (-((101/50:ℝ)^2 * (256/513))) ≤ pathWeight (fun t => wiener (path t).val) 256 := by
  have hp : profile 0 (coefficients centre) = fun k => ‖coefficients centre k‖ := by funext k; simp [profile]
  have mass := (fourier_majorant 0 centre).2
  rw [hp,centre_rows.2.1] at mass
  norm_num at mass
  have cap : wiener centreState.val ≤ 101/50 := mass
  unfold pathWeight
  apply exp_le_exp.mpr
  apply neg_le_neg
  have u := taper_action (h := 256) (by norm_num) 256 (101/50)
  norm_num at u
  convert le_trans _ u.le using 1 <;> try norm_num
  apply intervalIntegral.integral_mono_on (by norm_num)
    (path_mass_cont.pow 2 |>.intervalIntegrable ..) (by apply Continuous.intervalIntegrable; fun_prop)
  intro t _
  simp only [Pi.pow_apply]
  rw [path_mass,mul_pow,sq_abs]
  have nn : 0 ≤ wiener centreState.val := tsum_nonneg (fun _ => norm_nonneg _)
  have hh := pow_le_pow_left₀ nn cap 2
  unfold phi
  rw [mul_pow,mul_comm ((101/50:ℝ)^2)]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

theorem discounted_price :
    (∫ t in (0:ℝ)..256, pathWeight (fun s => wiener (path s).val) t * rate t) ≤
      (101/50)/257 + (256/513)*((401/10000)/sqrt 2) := by
  have c := pathWeight_regular (H := 256) (by norm_num) path_mass_cont.continuousOn
  apply le_trans _ rate_integral.le
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((c.1.mul rate_cont.continuousOn).intervalIntegrable_of_Icc (by norm_num)) (rate_cont.intervalIntegrable ..)
  intro t ht
  apply mul_le_of_le_one_left (rate_nonneg t)
  have h := pathWeight_antitone (H := 256) path_mass_cont.continuousOn
    (show (0:ℝ) ∈ Icc 0 256 by constructor <;> norm_num) ht ht.1
  simpa [pathWeight_zero] using h

theorem path_terminal : observable (path 256) = 1 := by
  have hz : (path 256).val = coefficients ([] : Poly) := by
    funext k
    change phi 256 • coefficients centre k = _
    rw [coefficients_zero ([] : Poly) k rfl]
    norm_num [phi]
  have h := finite_terminal [] (path 256) hz (M := 0) (by norm_num [ProducedMode.majorant,ThreeShear.bound]) (by norm_num)
  exact le_antisymm (G_le_one _) (by simpa using h)

end
end Toromi.Lifetime.Certificate
