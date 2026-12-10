import Toromi.NextReceiverBase

namespace Toromi.NextReceiver
open Sobolev PeriodicStability FixedReceiver SignedObservable Finset
open scoped InnerProductSpace
noncomputable section

private theorem bessel (a b u : CVec) (perp : inner ℂ b a = 0) :
    ‖b‖^2 * ‖inner ℂ a u‖^2 + ‖a‖^2 * ‖inner ℂ b u‖^2 ≤ (‖a‖*‖b‖*‖u‖)^2 := by
  by_cases za : a = 0
  · simp [za]
  by_cases zb : b = 0
  · simp [zb]
  have pa := norm_pos_iff.mpr za
  have pb := norm_pos_iff.mpr zb
  let e (i : Bool) : CVec := if i then ((‖a‖⁻¹ : ℝ) : ℂ) • a else ((‖b‖⁻¹ : ℝ) : ℂ) • b
  have rev : inner ℂ a b = 0 := by rw [←inner_conj_symm,perp]; simp
  have ortho : Orthonormal ℂ e := by
    refine ⟨?_,?_⟩
    · intro i
      cases i <;> simp [e,norm_smul,pa.ne',pb.ne']
    · intro i j hij
      cases i <;> cases j <;> simp_all [e,inner_smul_left,inner_smul_right]
  have h := ortho.sum_inner_products_le (s := univ) u
  simp [e,inner_smul_left] at h
  field_simp [pa.ne',pb.ne'] at h
  nlinarith only [h]

theorem orthogonal_symbol (k : Lattice) (w u v : CVec) (perp : inner ℂ w (freq k) = 0) :
    |work k u v w + work k v u w| ≤ length k * ‖w‖ * (‖u‖*‖v‖) := by
  let a := freq k
  have hlen : ‖a‖ = length k := by
    simp [a,length,EuclideanSpace.norm_eq,vector,freq,Fin.sum_univ_three,Complex.norm_intCast]
  rw [←hlen]
  have one (x y : CVec) : |work k x y w| ≤ ‖inner ℂ a x‖ * ‖inner ℂ w y‖ := by
    exact (Complex.abs_re_le_norm _).trans_eq (by simp [a])
  apply (abs_add_le ..).trans ((add_le_add (one u v) (one v u)).trans ?_)
  by_cases z : ‖a‖*‖w‖=0
  · rcases mul_eq_zero.mp z with h | h
    · simp [norm_eq_zero.mp h]
    · simp [norm_eq_zero.mp h]
  have P := mul_le_mul (bessel a w u perp) (bessel a w v perp) (by positivity) (by positivity)
  have h :
      (‖a‖*‖w‖)^2*(‖inner ℂ a u‖*‖inner ℂ w v‖ + ‖inner ℂ a v‖*‖inner ℂ w u‖)^2 ≤
      (‖a‖*‖w‖)^2*(‖a‖*‖w‖*(‖u‖*‖v‖))^2 := by
    nlinarith only [P,sq_nonneg (‖w‖^2*‖inner ℂ a u‖*‖inner ℂ a v‖-
      ‖a‖^2*‖inner ℂ w u‖*‖inner ℂ w v‖)]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp
    ((mul_le_mul_iff_right₀ (sq_pos_of_ne_zero z)).mp h)

end
end Toromi.NextReceiver
