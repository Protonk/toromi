import Toromi.EndpointConversion
import Toromi.StrongFourier

namespace Toromi.FiniteEvolution
open EndpointConversion Sobolev Complex
open scoped InnerProductSpace
noncomputable section

private theorem packed_dot (k : Lattice) (v : Vec) :
    Interpretation.embed (dotK (wave k) v) = inner ℂ (freq k) (packed v) := by
  apply Complex.ext <;>
    simp [dotK,wave,Interpretation.embed,packed,Interpretation.component,freq,
      PiLp.inner_apply,RCLike.inner_apply,Fin.sum_univ_three,Gaussian.scale,Gaussian.plus,
      Complex.mul_re,Complex.mul_im] <;> ring

private theorem packed_scale (v : Vec) (z : ℚ) :
    packed (v.scale z) = (z : ℂ) • packed v := by
  ext j
  fin_cases j <;> apply Complex.ext <;>
    simp [packed, Interpretation.component,Interpretation.embed, Vec.scale,Gaussian.scale,
      Complex.mul_re,Complex.mul_im]

private theorem packed_longitudinal (k : Lattice) (z : Gaussian) :
    packed (longitudinal (wave k) z) = Interpretation.embed z • freq k := by
  ext j
  fin_cases j <;> apply Complex.ext <;>
    simp [packed,longitudinal,Interpretation.component,Interpretation.embed,Gaussian.scale,wave,freq,
      Complex.mul_re,Complex.mul_im] <;> ring

private theorem embed_scale (z : Gaussian) (a : ℚ) :
    Interpretation.embed (z.scale a) = (a : ℂ) * Interpretation.embed z := by
  apply Complex.ext <;> simp [Interpretation.embed, Gaussian.scale, Complex.mul_re, Complex.mul_im]

theorem packed_pressure (k : Lattice) (z : Vec) :
    packed (leray (wave k) z) = projection k (packed z) := by
  by_cases hk : wave k = Wave.origin
  · have zero : k = 0 := congrArg seat hk
    subst k
    have f0 : freq 0 = 0 := by ext j; fin_cases j <;> simp [freq]
    simp [leray,hk,projection,f0]
  · rw [leray,if_neg hk,packed_add,packed_longitudinal,embed_scale,packed_dot]
    have sq : (length k : ℂ)^2 = ((wave k).sq : ℂ) := by exact_mod_cast frequency_sq k
    unfold projection
    rw [sq, sub_eq_add_neg,← neg_smul]
    push_cast
    congr 2
    ring

private theorem packed_advect (m n : Mode) :
    packed (advect m n) = (-I * inner ℂ (freq (seat n.k)) (packed m.v)) • packed n.v := by
  rw [← packed_dot]
  ext j
  fin_cases j <;> apply Complex.ext <;>
    simp [advect, packed,Interpretation.component,Interpretation.embed,Vec.mul,Gaussian.times,
      seat,wave,Complex.mul_re,Complex.mul_im] <;> ring

private theorem empty_coeff (k : Lattice) : coefficients [] k = 0 := coefficients_zero _ _ rfl

private theorem append_coeff (U V : Poly) (k : Lattice) :
    coefficients (U ++ V) k = coefficients U k + coefficients V k := by
  change packed (coeff (Toromi.add U V) _) = _
  rw [coeff_add, packed_add]
  rfl

private theorem one_row (m : Mode) (V : Poly) (k : Lattice) :
    coefficients (V.map fun n => ⟨m.k.plus n.k, advect m n⟩) k =
      (-I * inner ℂ (freq (k - seat m.k)) (packed m.v)) • coefficients V (k - seat m.k) := by
  induction V with
  | nil => simp [empty_coeff]
  | cons n V ih =>
    rw [List.map_cons, coefficients_cons, coefficients_cons, ih]
    have route : k = seat (m.k.plus n.k) ↔ k - seat m.k = seat n.k := by
      change k = seat m.k + seat n.k ↔ _
      rw [sub_eq_iff_eq_add, add_comm]
    by_cases h : k = seat (m.k.plus n.k)
    · have q := route.mp h
      rw [if_pos h, if_pos q, q, packed_advect, smul_add]
    · simp only [if_neg h,if_neg (mt route.mpr h)]

/-- Each left input row translates the complete right field. The resulting finite
ordered convolution sums to the full fixed-key Fourier series, including repeated keys. -/
theorem ordered_sum (U V : Poly) (k : Lattice) :
    HasSum (PeriodicStability.advectTerm (coefficients U) (coefficients V) k)
      (coefficients (convolution advect U V) k) := by
  induction U with
  | nil =>
    have z : PeriodicStability.advectTerm (coefficients []) (coefficients V) k = fun _ => 0 := by
      funext p
      simp [PeriodicStability.advectTerm,empty_coeff]
    rw [z]
    exact empty_coeff k ▸ (hasSum_zero : HasSum (fun _ : Lattice => (0 : CVec)) 0)
  | cons m U ih =>
    let p := seat m.k
    let z := (-I * inner ℂ (freq (k-p)) (packed m.v)) • coefficients V (k-p)
    have add := (hasSum_ite_eq p z).add ih
    change HasSum _ (coefficients ((V.map fun n => ⟨m.k.plus n.k,advect m n⟩) ++ _) k)
    rw [append_coeff,one_row]
    apply add.congr_fun
    intro q
    unfold PeriodicStability.advectTerm
    rw [coefficients_cons]
    by_cases h : q = p
    · subst q
      simp [p,z,inner_add_right,mul_add,add_smul]
    · simp only [p] at h
      simp [p,h]

theorem bilinear (U V : Poly) (k : Lattice) :
    coefficients (Sparse.B U V) k = PeriodicStability.bilinear (coefficients U) (coefficients V) k := by
  change packed (coeff (Sparse.B U V) (wave k)) = _
  rw [Sparse.at_B, packed_pressure,PeriodicStability.bilinear,(ordered_sum U V k).tsum_eq]
  rfl

theorem rhs (ν : ℚ) (U : Poly) (k : Lattice) :
    coefficients (ThreeShear.first ν U) k =
      PeriodicStability.vectorField (ν : ℝ) (coefficients U) k := by
  change packed (coeff (Sparse.merge (Toromi.laplacian ν U) (Sparse.B U U)) (wave k)) = _
  rw [Sparse.at_merge,packed_add,coeff_laplacian,packed_scale]
  change _ + coefficients (Sparse.B U U) k = _
  rw [bilinear,PeriodicStability.vectorField,PeriodicStability.laplacian,smul_smul]
  congr 1
  change _ = (((ν : ℝ) * -(length k)^2 : ℝ) : ℂ) • packed (coeff U (wave k))
  rw [frequency_sq]
  push_cast
  ring_nf

/-- For a constant finite reference the finite defect is its full projected unforced
vector field with a minus sign, at every lattice frequency. -/
theorem residual (U : Poly) (k : Lattice) :
    coefficients (ProducedMode.constantResidual U) k = -PeriodicStability.vectorField 1 (coefficients U) k := by
  change packed (coeff (Sparse.scale (-1) (ThreeShear.first 1 U)) (wave k)) = _
  rw [Sparse.at_scale,packed_scale]
  change ((-1 : ℚ) : ℂ) • coefficients (ThreeShear.first 1 U) k = _
  rw [rhs]
  simp

theorem admissible (U : Poly) (hr : isReal U = true) (hs : isSolenoidal U = true)
    (hz : meanZero U = true) : PeriodicStability.admissible (coefficients U) := by
  refine ⟨coefficients_zero _ _ (of_decide_eq_true hz), ?_, ?_⟩
  · intro k
    change packed (coeff U (wave k).neg) = _
    rw [(real_iff U).mp hr]
    ext j
    fin_cases j <;> simp [packed,coefficients,conjVec,Interpretation.component,Interpretation.embed,
      Vec.conj,Gaussian.conj,Complex.ext_iff]
  · intro k
    change inner ℂ (freq k) (packed (coeff U (wave k))) = 0
    rw [← packed_dot,(solenoidal_iff U).mp hs]
    apply Complex.ext <;> simp [Interpretation.embed, Gaussian.zero]

theorem reference_admissible : PeriodicStability.admissible (coefficients ProducedMode.reference) := by
  have hr := (List.all_eq_true.mp ProducedMode.flip_legal) ProducedMode.reference (.head _)
  simp only [Bool.and_eq_true_iff] at hr
  exact admissible _ hr.1.1 hr.1.2 hr.2

end
end Toromi.FiniteEvolution
