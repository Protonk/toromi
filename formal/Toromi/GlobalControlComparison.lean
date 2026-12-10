import Toromi.PeriodicIVP
import Toromi.CubicComparison

namespace Toromi.GlobalControl
open Set Filter Real SuccessorProcedure SameSolution
open scoped Topology
noncomputable section

/-- Comparison on one already existing prefix. The argument is made at a
first contact with the positive exponential, so it also covers zero enstrophy. -/
theorem enstrophy_decay {E R D : ℝ → ℝ} {t c : ℝ} (t0 : 0 ≤ t)
    (c0 : 0 ≤ c) (gap : c*sqrt 3 < 199/200)
    (cont : ContinuousOn E (Icc 0 t)) (initial : E 0 ≤ 3)
    (deriv : ∀ r ∈ Ico 0 t, HasDerivWithinAt E (D r) (Ici r) r)
    (law : ∀ r ∈ Ico 0 t, D r ≤ -2*(1-c*sqrt (E r))*R r)
    (poincare : ∀ r ∈ Ico 0 t, E r ≤ R r) : E t ≤ 3*exp (-t/100) := by
  let B (s : ℝ) := 3*exp (-s/100)
  have bd (s : ℝ) : HasDerivAt B (-(B s)/100) s := by
    convert! (((((hasDerivAt_id s).neg).div_const 100).exp).const_mul 3) using 1
    dsimp [B]; ring
  apply image_le_of_liminf_slope_right_lt_deriv_boundary (f' := D) (B := B) (B' := fun r => -(B r)/100) cont
    _ (by simpa [B] using initial) bd _ ⟨t0,le_rfl⟩
  · intro r hr z hz
    have d := (deriv r hr).mono (Ioi_subset_Ici_self)
    have lim := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi r) (lt_irrefl r)).mp d
    exact (lim.eventually_lt_const hz).frequently
  · intro r hr eq
    have bp : 0 < B r := mul_pos (by norm_num) (exp_pos _)
    have small : B r ≤ 3 := by
      have et := exp_le_one_iff.mpr (show -r/100 ≤ 0 by linarith only [hr.1])
      dsimp [B]; linarith
    have coeff := (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (eq.le.trans small)) c0).trans_lt gap
    have epos : 0 < E r := eq ▸ bp
    have slope := law r hr
    have compare := mul_le_mul_of_nonneg_left (poincare r hr) (show 0 ≤ 2*(1-c*sqrt (E r)) by linarith)
    have strict := mul_lt_mul_of_pos_right coeff epos
    rw [←eq]
    nlinarith only [slope,compare,strict]

/-- The paid integral of W₀² is a primitive A. The differential inequality for
H³ squared is the only required pairing with the full vector field. -/
theorem h3_paid {H A W D : ℝ → ℝ} {T B : ℝ} (t0 : 0 ≤ T)
    (cont : ContinuousOn H (Icc 0 T)) (acont : ContinuousOn A (Icc 0 T))
    (a0 : A 0 = 0) (h0 : 0 ≤ H 0) (budget : A T ≤ B)
    (hd : ∀ r ∈ Ico 0 T, HasDerivWithinAt H (D r) (Ici r) r)
    (ad : ∀ r ∈ Ico 0 T, HasDerivWithinAt A (W r) (Ici r) r)
    (price : ∀ r ∈ Ico 0 T, D r ≤ 64*W r*H r) :
    H T ≤ H 0*exp (64*B) := by
  let weight (r : ℝ) := exp (-(64*A r))
  have wd (r : ℝ) (hr : r ∈ Ico 0 T) : HasDerivWithinAt weight (weight r*(-(64*W r))) (Ici r) r :=
    (((ad r hr).const_mul 64).neg).exp
  have dec := image_le_of_deriv_right_le_deriv_boundary
    (cont.mul (show ContinuousOn weight (Icc 0 T) from continuous_exp.comp_continuousOn (acont.const_mul 64).neg))
    (fun r hr => (hd r hr).mul (wd r hr))
    (B := fun _ => H 0) (B' := fun _ => 0)
    (by simp [weight,a0]) continuousOn_const
    (fun r _ => hasDerivWithinAt_const r _ _)
    (fun r hr => by
      have pay := mul_le_mul_of_nonneg_right (price r hr) (exp_pos (-(64*A r))).le
      dsimp [weight] at *
      linarith only [pay]) ⟨t0,le_rfl⟩
  have out := mul_le_mul_of_nonneg_right dec (exp_pos (64*A T)).le
  change H T*exp (-(64*A T))*exp (64*A T) ≤ H 0*exp (64*A T) at out
  rw [mul_assoc,←exp_add,neg_add_cancel,exp_zero,mul_one] at out
  exact out.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) h0)

/-- Toromi's actual maximal alternative excludes a finite endpoint using a
single uniform bound on all attained H³ norms. -/
theorem global_of_h3_bound (M : MaximalIVP) (v : State) {C : ℝ}
    (bound : ∀ t, 0 ≤ t → before (M.limit v) t → ‖hilbert3 (M.value v t)‖ ≤ C) :
    M.limit v = none := by
  cases h : M.limit v with
  | none => rfl
  | some m =>
    obtain ⟨s,hs,hc⟩ := M.alternative v m h 0 le_rfl (M.positive v m h) C
    have life : before (M.limit v) s := by
      intro n hn
      rw [h] at hn
      simpa [Option.some.inj hn] using hs.2
    exact False.elim ((not_lt_of_ge (bound s hs.1 life)) hc)

/-- Young's split leaves a twentieth of the full dissipation available for
the perturbation, including when either incoming norm vanishes. -/
theorem perturbation_price {x y z A d : ℝ} (x0 : 0 ≤ x) (z0 : 0 ≤ z) (small : x ≤ 1/10)
    (interp : y^2 ≤ x*z) (equation : d+z ≤ A*y+y^2/2) :
    d+z/20 ≤ (5/18)*A^2*x := by
  have ar := mul_le_mul_of_nonneg_left interp (sq_nonneg A)
  have young : A*y ≤ (9/10)*z+(5/18)*A^2*x := by
    by_contra! fail
    have base : 0 ≤ (9/10)*z+(5/18)*A^2*x := by positivity
    have squares := mul_self_lt_mul_self base fail
    nlinarith only [squares,ar,sq_nonneg (9/10*z-5/18*A^2*x)]
  have absorb := mul_le_mul_of_nonneg_right small z0
  linarith only [young,equation,absorb,interp]

theorem numeric_budgets :
    (89/90 : ℝ) < (199/200)^2 ∧
    (3:ℝ)*((11/2)-(199/200))/(199/200)^2 < 15 ∧
    41*(782:ℝ)/32000^4 + 144/2^65 < 1/2^44 ∧
    (3^25:ℝ)/2^44 < 1/20 := by norm_num

end
end Toromi.GlobalControl
