import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A scalar comparison used with the squared normalized L² error. The
energy differential inequality and the smooth solution furnishing that error
are explicit hypotheses of this real-variable theorem. -/

namespace Toromi.ShearStability
open Real Set

/-- The single-derivative heat multiplier in the mild existence proof. -/
theorem heat_multiplier {s : ℝ} (hs : 0 < s) (x : ℝ) :
    x * exp (-(s*x^2)) ≤ 1 / sqrt s := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (sqrt_pos.mpr hs)]
  have sq : (x * sqrt s)^2 = s*x^2 := by rw [mul_pow, sq_sqrt hs.le]; ring
  nlinarith [sq_nonneg (x * sqrt s - 1/2), add_one_le_exp (s*x^2)]

/-- At Tloc the mild map sends the radius-16 ball into radius 12 and its
Lipschitz bound there equals 1/2. The bilinear norm estimate is on paper. -/
theorem lifespan_budget :
    8 + 2 * sqrt (1/16384 : ℝ) * 16^2 = 12 ∧
      2 * sqrt (1/16384 : ℝ) * (16+16) = 1/2 := by
  have hroot : sqrt (16384 : ℝ) = 128 := by
    rw [show (16384 : ℝ) = 128^2 by norm_num, sqrt_sq (by norm_num : (0 : ℝ) ≤ 128)]
  norm_num [hroot]

private theorem regularized_slope {e d g f ε : ℝ} (he : 0 ≤ e) (hg : 0 ≤ g)
    (hf : 0 ≤ f) (hε : 0 < ε) (hd : d ≤ 2 * g * e + 2 * f * sqrt e) :
    d / (2 * sqrt (e + ε^2)) ≤ g * sqrt (e + ε^2) + f := by
  have pos : 0 < e + ε^2 := by positivity
  apply (div_le_iff₀ (mul_pos (by norm_num) (sqrt_pos.mpr pos))).2
  calc
    d ≤ 2 * g * e + 2 * f * sqrt e := hd
    _ ≤ 2 * g * (e + ε^2) + 2 * f * sqrt (e + ε^2) := by
      gcongr <;> linarith [sq_nonneg ε]
    _ = 2 * g * sqrt (e + ε^2)^2 + 2 * f * sqrt (e + ε^2) := by rw [sq_sqrt pos.le]
    _ = _ := by ring

/-- A quadratic residual yields cubic L² error on an interval of smooth
existence. The proof differentiates √(E+ε²) and takes ε down to zero. -/
theorem cubic_error {E dE : ℝ → ℝ} {g r T : ℝ} (hg : 0 ≤ g) (hr : 0 ≤ r)
    (hcont : ContinuousOn E (Icc 0 T)) (h0 : E 0 = 0)
    (hE : ∀ x ∈ Icc 0 T, 0 ≤ E x)
    (hd : ∀ x ∈ Ioo 0 T, HasDerivAt E (dE x) x)
    (henergy : ∀ x ∈ Ioo 0 T, dE x ≤ 2 * g * E x + 2 * (r * x^2) * sqrt (E x))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    sqrt (E t) ≤ exp (g*t) * (r*t^3/3) := by
  have estimate : exp (-(g*t)) * sqrt (E t) ≤ r*t^3/3 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let F := fun x : ℝ => exp (-(g*x)) * sqrt (E x + ε^2) - r*x^3/3
    have Fc : ContinuousOn F (Icc 0 T) := by dsimp [F]; fun_prop
    have slope (x : ℝ) (hx : x ∈ Ioo 0 T) : ∃ d, HasDerivAt F d x ∧ d ≤ 0 := by
      have he := hE x ⟨hx.1.le, hx.2.le⟩
      have pos : 0 < E x + ε^2 := by positivity
      have hexd : HasDerivAt (fun y : ℝ => exp (-(g*y))) (exp (-(g*x)) * (-g)) x := by
        simpa using (((hasDerivAt_id x).const_mul g).fun_neg.exp)
      have hroot := ((hd x hx).add_const (ε^2)).sqrt pos.ne'
      have hcub : HasDerivAt (fun y : ℝ => r*y^3/3) (r*x^2) x := by
        convert! ((((hasDerivAt_id x).fun_pow 3).const_mul r).div_const 3) using 1
        simp
        ring
      refine ⟨_, (hexd.fun_mul hroot).fun_sub hcub, ?_⟩
      have hf : 0 ≤ r*x^2 := mul_nonneg hr (sq_nonneg _)
      have bound := regularized_slope he hg hf hε (henergy x hx)
      have posExp := exp_pos (-(g*x))
      have smallExp : exp (-(g*x)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hg hx.1.le))
      nlinarith [mul_le_mul_of_nonneg_left bound posExp.le, mul_le_of_le_one_left hf smallExp]
    have anti : AntitoneOn F (Icc 0 T) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) Fc
      · intro x hx
        rw [interior_Icc] at hx
        obtain ⟨d, h, _⟩ := slope x hx
        exact h.differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        obtain ⟨d, h, hle⟩ := slope x hx
        rwa [h.deriv]
    have both := anti (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl, ht.1.trans ht.2⟩) ht ht.1
    have first : F 0 = ε := by simp [F, h0, Real.sqrt_sq hε.le]
    rw [first] at both
    have mono := mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (show E t ≤ E t + ε^2 by linarith [sq_nonneg ε])) (exp_pos (-(g*t))).le
    dsimp [F] at both
    linarith
  rw [exp_neg, ← div_eq_inv_mul] at estimate
  simpa [mul_comm] using (div_le_iff₀ (exp_pos (g*t))).mp estimate

/-- The concrete certificate constants on the complete observation interval. -/
theorem coefficient_error_budget {q t : ℝ} (ht : t ∈ Icc 0 (1/32768 : ℝ))
    (hq : q ≤ exp (107*t) * (632*t^3/3)) : q ≤ t^2/64 := by
  have hx : 107*t ≤ 1/2 := by linarith [ht.2]
  have hsmall := Real.add_one_le_exp (-(107*t))
  rw [exp_neg, inv_eq_one_div] at hsmall
  have hinv : (1/2 : ℝ) ≤ 1 / exp (107*t) := by linarith
  have hexp : exp (107*t) ≤ 2 := by
    have := (le_div_iff₀ (exp_pos _)).mp hinv
    linarith
  have hnon : 0 ≤ 632*t^3/3 := by have := ht.1; positivity
  have h := (hq.trans (mul_le_mul_of_nonneg_right hexp hnon))
  nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg t), sq_nonneg t]

/-- Transferring the signed Taylor coefficient to the actual observable uses
only the receiver's unit bound in the normalized L² norm. -/
theorem receiver_lower {observed q t : ℝ} (ht : t ∈ Icc 0 (1/32768 : ℝ))
    (hq : q ≤ exp (107*t) * (632*t^3/3))
    (hread : |observed - t^2/8| ≤ q) : t^2/16 ≤ observed := by
  have h := (abs_le.mp (hread.trans (coefficient_error_budget ht hq))).1
  nlinarith [sq_nonneg t]

/-- Transfer after integration, with just the uniform cubic majorant. -/
theorem receiver_from_cubic {t observed : ℝ} (ht : t ∈ Icc 0 (1/32768 : ℝ))
    (hread : t^2/8 - (1264/3)*t^3 ≤ observed) : t^2/16 ≤ observed := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg t), sq_nonneg t]

end Toromi.ShearStability
