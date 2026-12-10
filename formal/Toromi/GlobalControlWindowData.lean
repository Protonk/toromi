import Toromi.GlobalControlSymbol
import Toromi.GlobalControlHeatBootstrap

namespace Toromi.GlobalControl
open Sobolev PeriodicStability SuccessorProcedure EndpointConversion OpeningPolynomial HeatTest Set Finset
open scoped InnerProductSpace
noncomputable section

private def heatHil (n : ℕ) (s : ℝ) : Hilbert :=
  Real.exp (-s) • row n slow + (Real.exp (-s))^4 • row n fast

private theorem heat_modes (n : ℕ) (s : ℝ) (k : Lattice) :
    heatHil n s k = PeriodicStability.weighted n (heat (Real.exp (-s))) k := by
  change Real.exp (-s) • (length k^n • coefficients slow k) +
    (Real.exp (-s))^4 • (length k^n • coefficients fast k) = length k^n • _
  simp only [heat,Pi.add_apply,Pi.smul_apply,smul_add]; module

private theorem heat_regular (s : ℝ) (n : ℕ) : regular n (heat (Real.exp (-s))) := by
  have h := (lp.memℓp (heatHil n s)).summable (by norm_num : 0 < (2:ENNReal).toReal)
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,heat_modes,norm_weighted,regular] using h

private theorem heat_legal (s : ℝ) : admissible (heat (Real.exp (-s))) := by
  have e := MildState.even_weight (fun k => Real.exp (-(length k)^2*s))
    (fun k => by rw [MildState.length_neg]) OpeningPolynomial.legalA
  rw [funext (HeatTest.is_heat (s := s))]
  exact e

def heatState (s : ℝ) : State := ⟨heat (Real.exp (-s)),heat_legal s,heat_regular s 5⟩
def heatError (v : State) (s : ℝ) := (PeriodicIVP.flow.value v s).val - (heatState s).val
def heatErrorState (v : State) (s : ℝ) : State :=
  ⟨heatError v s,SuccessorStrong.admissible_sub (PeriodicIVP.flow.value v s).property.1 (heat_legal s),
    SuccessorStrong.regular_sub (PeriodicIVP.flow.value v s).property.2 (heat_regular s 5)⟩

theorem heat_hilbert (s : ℝ) : hilbert3 (heatState s) = heatHil 3 s := by
  apply lp.ext; funext k; exact (heat_modes 3 s k).symm

theorem heat_error_continuous (v : State) {T : ℝ} (hT : 0 ≤ T) (live : before (PeriodicIVP.flow.limit v) T) :
    ContinuousOn (fun s => hilbert3 (heatErrorState v s)) (Icc 0 T) := by
  have c : Continuous (heatHil 3) := by unfold heatHil; fun_prop
  apply ((PeriodicIVP.flow.continuous3 v T hT live).sub c.continuousOn).congr
  intro s _
  apply lp.ext; funext k
  change length k^3 • ((PeriodicIVP.flow.value v s).val k - (heatState s).val k) =
    length k^3 • (PeriodicIVP.flow.value v s).val k - heatHil 3 s k
  rw [smul_sub,heat_modes]; rfl

theorem heat_error_derivative (v : State) {s : ℝ} (hs : 0 ≤ s) (live : before (PeriodicIVP.flow.limit v) s)
    (k : Lattice) : HasDerivWithinAt (fun t => heatError v t k)
      (-(length k)^2 • heatError v s k + bilinear (PeriodicIVP.flow.value v s).val (PeriodicIVP.flow.value v s).val k) (Ici s) s := by
  have d := OpeningWeight.coefficient_right PeriodicIVP.flow v k hs live
  have e : HasDerivAt (fun t => heat (Real.exp (-t)) k) (-(length k)^2 • heat (Real.exp (-s)) k) s := by
    simp_rw [is_heat]
    have g := ((((hasDerivAt_id s).const_mul (-(length k)^2)).exp).smul_const (coefficients CubicData.C0 k))
    convert! g using 1
    simp only [id_eq,mul_one,smul_smul]
    congr 1
    ring
  have mix := d.sub e.hasDerivWithinAt
  convert! mix using 1
  change -(length k)^2 • ((PeriodicIVP.flow.value v s).val k - heat (Real.exp (-s)) k) + _ =
    vectorField 1 (PeriodicIVP.flow.value v s).val k - _
  simp only [vectorField,one_smul,PeriodicStability.laplacian,smul_sub]; abel

theorem heat_source_price (v : State) (s : ℝ) (S : Finset Lattice) :
    let f := (PeriodicIVP.flow.value v s).val
    let e := heatError v s
    (∑ k ∈ S, negativeRow (bilinear f f) k) ≤
      amplitude (Real.exp (-s))*wiener e+(wiener e)^2/2+defect (Real.exp (-s)) := by
  intro f e
  let g := heatState s
  let d k := bilinear f f k-bilinear g.val g.val k
  let n := bilinear g.val g.val
  have h := wiener_difference (PeriodicIVP.flow.value v s) g
  change Summable (negativeRow d) ∧ (∑' k, negativeRow d k) ≤ wiener g.val*wiener e + (wiener e)^2/2 at h
  have nsum := (wiener_self g).1
  have res : (∑' k, negativeRow n k) ≤ defect (Real.exp (-s)) := residual_bound (Real.exp_pos _).le
  have b : wiener g.val ≤ amplitude (Real.exp (-s)) := heat_mass (Real.exp_pos _).le
  have each (k : Lattice) : negativeRow (bilinear f f) k ≤ negativeRow d k+negativeRow n k := by
    simp only [negativeRow,←mul_add]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (norm_nonneg _))
    have eq : bilinear f f k = d k+n k := by simp [d,n]
    conv_lhs => rw [eq]
    exact norm_add_le ..
  have positive (a : Coeffs) (k : Lattice) : 0 ≤ negativeRow a k := mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)
  have cost := (sum_le_sum (fun k (_ : k ∈ S) => each k)).trans_eq (sum_add_distrib ..)
  have pay := add_le_add ((h.1.sum_le_tsum S (fun k _ => positive d k)).trans h.2)
    ((nsum.sum_le_tsum S (fun k _ => positive n k)).trans res)
  have nonneg : 0 ≤ wiener e := tsum_nonneg (fun _ => norm_nonneg _)
  exact cost.trans (pay.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right b nonneg) le_rfl) le_rfl))

end
end Toromi.GlobalControl
