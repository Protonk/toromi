import Toromi.LifetimeCertificateActual

namespace Toromi.Lifetime.Certificate
open Sobolev PeriodicStability EndpointConversion GlobalControl SuccessorProcedure Real Set
noncomputable section

def shearTable : Poly :=
  [⟨⟨-1,0,0⟩,ThreeShear.realVec 0 (1/2) 0⟩,⟨⟨1,0,0⟩,ThreeShear.realVec 0 (1/2) 0⟩]

theorem shear_legal : admissible (coefficients shearTable) :=
  FiniteEvolution.admissible _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

def shearState (r : ℝ) : State := by
  let a := MildState.packed _ (finite_square_summable 3 shearTable) shear_legal
  have raw : MildState.raw (r • a) = r • coefficients shearTable := by
    rw [OpeningPolynomial.raw_scale,OpeningPolynomial.raw_table]
  refine ⟨r • coefficients shearTable,raw ▸ MildState.raw_admissible (r • a),?_⟩
  apply ((finite_square_summable 5 shearTable).mul_left (|r|^2)).congr
  intro k
  simp only [profile,Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem shear_vector (r : ℝ) (k : Lattice) :
    vectorField 1 (shearState r).val k = (-r) • coefficients shearTable k := by
  let a := MildState.packed _ (finite_square_summable 3 shearTable) shear_legal
  have ra : MildState.raw a = coefficients shearTable := OpeningPolynomial.raw_table _ _
  have rb : MildState.raw (r • a) = (shearState r).val := by rw [OpeningPolynomial.raw_scale,ra]; rfl
  have zb : Sparse.B shearTable shearTable = [] := by decide +kernel
  have b : bilinear (shearState r).val (shearState r).val k = 0 := by
    rw [←rb,←OpeningPolynomial.decode_product]
    simp only [MildState.bounded_product.smul_left,MildState.bounded_product.smul_right,
      map_smul,OpeningPolynomial.decode_product,ra,←FiniteEvolution.bilinear,zb,coefficients_zero [] k rfl,smul_zero]
  rw [vectorField,b,add_zero,one_smul]
  change -(length k ^ 2) • r • coefficients shearTable k = _
  by_cases mem : wave k ∈ shearTable.map Mode.k
  · have support : ∀ l ∈ shearTable.map Mode.k, l.sq = 1 := by decide +kernel
    have hl := frequency_sq k
    rw [support _ mem] at hl
    norm_cast at hl
    simp [hl]
  · simp [coefficients_zero _ _ (coeff_outside _ _ mem)]

theorem shear_norm_row (r : ℝ) (k : Lattice) :
    ‖(shearState r).val k‖ =
      (if k = (-1,0,0) then |r|/2 else 0) + (if k = (1,0,0) then |r|/2 else 0) := by
  let j : Lattice := (-1,0,0)
  let l : Lattice := (1,0,0)
  have jl : j ≠ l := by decide
  let v := ThreeShear.realVec 0 (1/2) 0
  have nv : ‖packed v‖ = 1/2 := by
    rw [EuclideanSpace.norm_eq]
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0:ℝ) < 1/2)).mpr
    norm_num [v,packed,ThreeShear.realVec,Interpretation.component,Interpretation.embed,Fin.sum_univ_three,
      Complex.sq_norm,Complex.normSq_apply,show (2 : Fin 3) ≠ 0 by decide]
  change ‖r • coefficients shearTable k‖ = _
  simp only [norm_smul,Real.norm_eq_abs,shearTable,coefficients_cons,coefficients_zero [] k rfl,add_zero]
  change |r| * ‖if k=j then packed v + (if k=l then packed v else 0) else (if k=l then packed v else 0)‖ = _
  change _ = (if k=j then |r|/2 else 0) + (if k=l then |r|/2 else 0)
  by_cases hj : k=j
  · subst k; simp [jl,nv]; ring
  by_cases hl : k=l
  · subst k; simp [jl.symm,nv]; ring
  simp [hj,hl]

theorem shear_mass (r : ℝ) : wiener (shearState r).val = |r| := by
  let j : Lattice := (-1,0,0)
  let l : Lattice := (1,0,0)
  unfold wiener
  simp_rw [shear_norm_row]
  rw [((hasSum_ite_eq j (|r|/2)).summable).tsum_add ((hasSum_ite_eq l (|r|/2)).summable)]
  simp

def heatShear (t : ℝ) := shearState (exp (-t))

theorem shear_segment (A : ℝ) {H : ℝ} (hH : 0 ≤ H) :
    observable (shearState A) = pathWeight (fun t => |A| * exp (-t)) H *
      observable (shearState (A * exp (-H))) := by
  let V (t : ℝ) := shearState (A * exp (-t))
  have cv : Continuous (fun t => hilbert3 (V t)) := by
    have eq : (fun t => hilbert3 (V t)) = fun t => (A * exp (-t)) • hilbert3 (shearState 1) := by
      funext t
      apply lp.ext
      funext k
      change length k ^ 3 • ((A * exp (-t)) • coefficients shearTable k) =
        (A * exp (-t)) • length k ^ 3 • (1:ℝ) • coefficients shearTable k
      rw [one_smul,smul_comm]
    rw [eq]; fun_prop
  have h := observable_residual (V 0) V (fun _ _ => 0) (fun _ => 0)
    hH cv.continuousOn continuousOn_const (fun _ _ => le_rfl) (by
      intro t _ k
      change HasDerivWithinAt _ (vectorField 1 (shearState (A * exp (-t))).val k + 0) _ _
      rw [shear_vector,add_zero]
      have d : HasDerivAt (fun s : ℝ => exp (-s)) (-exp (-t)) t := by
        simpa using ((hasDerivAt_id t).neg.exp)
      have dr : HasDerivAt (fun s : ℝ => A * exp (-s)) (-(A * exp (-t))) t := by
        simpa only [mul_neg] using d.const_mul A
      exact (dr.smul_const (coefficients shearTable k)).hasDerivWithinAt) (fun _ _ _ => by simp [negativeRow])
  dsimp only at h
  simp only [sub_self,minusOne,negativeRow,Pi.zero_apply,norm_zero,mul_zero,tsum_zero,
    intervalIntegral.integral_zero,zero_add,abs_nonpos_iff,sub_eq_zero] at h
  simpa only [V,neg_zero,exp_zero,mul_one,shear_mass,abs_mul,abs_of_pos (exp_pos _)] using h

theorem heat_segment {H : ℝ} (hH : 0 ≤ H) :
    observable (heatShear 0) = pathWeight (fun t => exp (-t)) H * observable (heatShear H) := by
  simpa [heatShear] using shear_segment 1 hH

end
end Toromi.Lifetime.Certificate
