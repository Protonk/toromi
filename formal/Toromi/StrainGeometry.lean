import Toromi.StrainField
import Toromi.HalfPeriod
import Mathlib.Analysis.Normed.Group.FunctionSeries

namespace Toromi.StrainField
open Sobolev PeriodicStability TorusSeries SuccessorProcedure Finset
open scoped InnerProductSpace
noncomputable section

theorem row_norm_sq (k : Lattice) (z : CVec) (div : inner ℂ (freq k) z = 0) :
    ‖row k z‖^2 = (length k)^2*‖z‖^2/2 := by
  have general : 2*‖row k z‖^2 = (length k)^2*‖z‖^2 + ‖inner ℂ (freq k) z‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,length,EuclideanSpace.real_norm_sq_eq,PiLp.norm_sq_eq_of_L2]
    simp only [Fintype.sum_prod_type,Fin.sum_univ_three,row_apply,grad,symbol,
      PiLp.inner_apply,RCLike.inner_apply,freq,vector,
      ←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    norm_num [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.div_re,Complex.div_im,Matrix.cons_val_two]
    ring
  rw [div,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at general
  linarith only [general]

theorem grad_absolute (u : State) (i j : Fin 3) : Summable (fun k => ‖grad k (u.val k) i j‖) :=
  first u.val j i (OpeningWeight.sobolev_fourier 1 u.val u.property.1.1
    (lower_order u.property.1.1 (by decide) u.property.2)).1

theorem grad_conj (u : State) (k : Lattice) (i j : Fin 3) :
    grad (-k) (u.val (-k)) i j = star (grad k (u.val k) i j) := by
  have neg : vector (-k) = -vector k := by ext l; fin_cases l <;> simp [vector]
  rw [u.property.1.2.1]
  simp [grad,symbol,neg,conjVec]

theorem real_gradient (u : State) (x : Point) (i j : Fin 3) : (gradient u.val x i j).im = 0 := by
  have h := congrArg Complex.im (TorusCalculus.conjugate_series (fun k => grad k (u.val k) i j) (fun k => grad_conj u k i j) x)
  change -(gradient u.val x i j).im = (gradient u.val x i j).im at h
  linarith

theorem continuous_gradient (u : State) (i j : Fin 3) : Continuous (fun x => gradient u.val x i j) := by
  refine continuous_tsum (u := fun k => ‖grad k (u.val k) i j‖) ?_ (grad_absolute u i j) ?_
  · intro k
    unfold character angle
    fun_prop
  · intro k x
    simp only [norm_mul,unit,one_mul,le_refl]

theorem trace_zero (u : State) (x : Point) : (gradient u.val x).trace = 0 := by
  have h := TorusCalculus.divergence _ u.property.1 u.property.2 x
  have a (n : ℕ) (b : n+2 ≤ 5) := (OpeningWeight.sobolev_fourier n u.val u.property.1.1
    (lower_order u.property.1.1 b u.property.2)).1
  simpa only [Matrix.trace,Matrix.diag,gradient,grad,velocity_partial _ _ _ (a 0 (by decide)) (a 1 (by decide))] using h

theorem synthesis (u : State) (x : Point) (i j : Fin 3) :
    series (fun k => row k (u.val k) (i,j)) x = sym (gradient u.val x) i j := by
  change (∑' k, character k x*((grad k (u.val k) i j+grad k (u.val k) j i)/2)) = _
  simp only [mul_div_assoc',tsum_div_const]
  change series (fun k => grad k (u.val k) i j+grad k (u.val k) j i) x / 2 = _
  rw [TorusCalculus.series_add (grad_absolute u i j) (grad_absolute u j i)]
  rfl

theorem row_real (u : State) (k : Lattice) (ij : Fin 3 × Fin 3) :
    row (-k) (u.val (-k)) ij = star (row k (u.val k) ij) := by
  obtain ⟨i,j⟩ := ij
  simp only [row_apply,grad_conj,star_div₀,star_add,star_ofNat]

theorem row_zero (k : Lattice) : row k 0 = 0 := by ext ij; simp [row,grad]

theorem row_support (u : State) (h : HalfPeriod.supported u.val) (k : Lattice) (hk : k.2.2%2 ≠ 0) :
    row k (u.val k)=0 := by rw [h k hk,row_zero]

theorem row_absolute (u : State) : Summable (fun k => ‖row k (u.val k)‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
    (OpeningWeight.sobolev_fourier 1 _ u.property.1.1 (lower_order u.property.1.1 (by decide) u.property.2)).1
  intro k
  have E := row_norm_sq k _ (u.property.1.2.2 k)
  unfold profile
  rw [pow_one]
  have L : 0 ≤ length k := norm_nonneg _
  nlinarith [sq_nonneg (length k*‖u.val k‖),mul_nonneg L (norm_nonneg (u.val k))]

private theorem weighted_eq (u : State) (k : Lattice) :
    (length k)^2*‖row k (u.val k)‖^2 = (profile 2 u.val k)^2/2 := by
  rw [row_norm_sq _ _ (u.property.1.2.2 k)]
  unfold profile
  ring

theorem row_energy (u : State) : Summable (fun k => (length k)^2*‖row k (u.val k)‖^2) := by
  simp_rw [weighted_eq]
  exact (lower_order u.property.1.1 (by decide : 2 ≤ 5) u.property.2).div_const 2

theorem row_l2 (u : State) : (∑' k, ‖row k (u.val k)‖^2)=(sizeAt 1 u.val)^2/2 := by
  simp_rw [fun k => row_norm_sq k _ (u.property.1.2.2 k)]
  rw [tsum_div_const,sizeAt,totalSize,Real.sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _))]
  simp [profile,mul_pow]

theorem row_h1 (u : State) : (∑' k, (length k)^2*‖row k (u.val k)‖^2)=(sizeAt 2 u.val)^2/2 := by
  simp_rw [weighted_eq]
  rw [tsum_div_const,sizeAt,totalSize,Real.sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _))]

end
end Toromi.StrainField
