import Toromi.Handoff
import Toromi.Continuation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace Toromi.HeatHandoff
open Real Toromi.Handoff
/-- Tomorrow's approximation and radius depend only on this rational record. -/
structure Ball where
  dropped : Bool
  radius : ℚ
  nonnegative : 0 ≤ radius

def durationQ (c : Ball) : ℚ := if c.dropped then 1/1024 else 1/2048

def advance (c : Ball) : Ball :=
  ⟨true, if c.dropped then c.radius + 1 else c.radius + 1/4 + 1, by
    have h := c.nonnegative
    split <;> linarith⟩

def opening : Ball := ⟨false,1/4,by norm_num⟩

theorem schedule :
    durationQ opening = 1/2048 ∧ (advance opening).radius = 3/2 ∧
    durationQ (advance opening) = 1/1024 ∧ (advance (advance opening)).radius = 5/2 := by
  decide +kernel

noncomputable section

/-- z encodes the real amplitudes (z.re,z.im/8) of F₁,F₂. Their H³ norm is ‖z‖. -/
def heat (t : ℝ) (z : ℂ) : ℂ := ⟨exp (-t)*z.re, exp (-4*t)*z.im⟩
def old : ℂ := ⟨1,1⟩
def newCenter : ℂ := 1

theorem heat_append (s t : ℝ) (z : ℂ) : heat (s+t) z = heat t (heat s z) := by
  apply Complex.ext <;> simp [heat, neg_add_rev, mul_add, Real.exp_add] <;> ring

private theorem contraction {t : ℝ} (ht : 0 ≤ t) (x y : ℂ) :
    ‖heat t x - heat t y‖ ≤ ‖x-y‖ := by
  have e1 : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have e4 : exp (-4*t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have part (a d : ℝ) (h : 0 ≤ a) (h' : a ≤ 1) : (a*d)^2 ≤ d^2 := by
    rw [mul_pow]
    have b := mul_le_mul h' h' h zero_le_one
    nlinarith [mul_le_mul_of_nonneg_right b (sq_nonneg d)]
  have h1 := part _ (x.re-y.re) (exp_pos _).le e1
  have h4 := part _ (x.im-y.im) (exp_pos _).le e4
  have hsq : ‖heat t x - heat t y‖^2 ≤ ‖x-y‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,heat]
    nlinarith
  nlinarith [norm_nonneg (x-y), norm_nonneg (heat t x-heat t y)]

private theorem drift {t : ℝ} (ht : 0 ≤ t) :
    ‖heat t old - old‖ ≤ 5*t ∧ ‖heat t newCenter - newCenter‖ ≤ t := by
  have one (a : ℝ) (h : 0 ≤ a) : |exp (-a)-1| ≤ a := by
    rw [abs_of_nonpos (sub_nonpos.mpr (exp_le_one_iff.mpr (by linarith)))]
    linarith [add_one_le_exp (-a)]
  constructor
  · apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [heat,old,Complex.sub_re,Complex.sub_im,mul_one]
    have hh := one (4*t) (by positivity)
    rw [neg_mul] at *
    linarith [one t ht]
  · apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simpa [heat,newCenter] using one t ht

theorem heat_handoff (z : ℂ) (initial : ‖z-old‖ ≤ 1/4) :
    (∀ t : ℝ, 0 ≤ t → ‖heat t z-old‖ ≤ firstRadius t) ∧
    (∀ s : ℝ, 0 ≤ s → ‖heat (1/2048+s) z-newCenter‖ ≤ secondRadius s) := by
  have stage t (ht : 0 ≤ t) : ‖heat t z-old‖ ≤ firstRadius t := by
    have h := norm_sub_le_norm_sub_add_norm_sub (heat t z) (heat t old) old
    unfold firstRadius
    linarith [(contraction ht z old).trans initial,(drift ht).1]
  refine ⟨stage, ?_⟩
  intro s hs
  have cost : ‖old-newCenter‖ = 1 := by
    have e : old-newCenter = Complex.I := by apply Complex.ext <;> norm_num [old,newCenter]
    rw [e,Complex.norm_I]
  have sw := norm_sub_le_norm_sub_add_norm_sub (heat (1/2048) z) old newCenter
  rw [cost] at sw
  have t1 := stage (1/2048) (by norm_num)
  rw [heat_append]
  have last := norm_sub_le_norm_sub_add_norm_sub (heat s (heat (1/2048) z)) (heat s newCenter) newCenter
  unfold firstRadius at t1
  unfold secondRadius
  linarith [contraction hs (heat (1/2048) z) newCenter,(drift hs).2]

/-- The old center itself is a legal initial datum. Forgetting to pay for the removal
would enclose its actual endpoint in a radius that is strictly too small. -/
theorem unpaid_fails : firstRadius (1/2048) < ‖heat (1/2048) old-newCenter‖ := by
  have h := Complex.abs_im_le_norm (heat (1/2048) old-newCenter)
  have hi : (heat (1/2048) old-newCenter).im = exp (-(1/512:ℝ)) := by
    norm_num [heat,old,newCenter]
  rw [hi,abs_of_pos (exp_pos _)] at h
  unfold firstRadius
  linarith [add_one_le_exp (-(1/512:ℝ))]

def center (c : Ball) : ℂ := if c.dropped then newCenter else old
def compatible (c : Ball) (z : ℂ) := ‖z-center c‖ ≤ (c.radius : ℝ)

theorem advance_sound (c : Ball) (z : ℂ) (h : compatible c z) :
    compatible (advance c) (heat (durationQ c) z) := by
  have cost : ‖old-newCenter‖ = 1 := by
    have e : old-newCenter = Complex.I := by apply Complex.ext <;> norm_num [old,newCenter]
    rw [e,Complex.norm_I]
  cases b : c.dropped
  · simp [compatible,center,b] at h
    simp [compatible,center,advance,durationQ,b]
    have ctr := (contraction (by norm_num : (0:ℝ) ≤ 1/2048) z old).trans h
    have dr := (drift (by norm_num : (0:ℝ) ≤ 1/2048)).1
    have localBound := norm_sub_le_norm_sub_add_norm_sub (heat (1/2048) z) (heat (1/2048) old) old
    have sw := norm_sub_le_norm_sub_add_norm_sub (heat (1/2048) z) old newCenter
    linarith
  · simp [compatible,center,b] at h
    simp [compatible,center,advance,durationQ,b]
    have ctr := (contraction (by norm_num : (0:ℝ) ≤ 1/1024) z newCenter).trans h
    have dr := (drift (by norm_num : (0:ℝ) ≤ 1/1024)).2
    have localBound := norm_sub_le_norm_sub_add_norm_sub (heat (1/1024) z) (heat (1/1024) newCenter) newCenter
    linarith

def procedure : Continuation.Procedure ℝ ℂ Ball (fun t x => some (heat t x)) compatible where
  duration c := (durationQ c : ℝ)
  next := advance
  positive c := by cases b : c.dropped <;> norm_num [durationQ,b]
  realized c := ⟨center c, by simpa [compatible] using (show (0:ℝ) ≤ c.radius by exact_mod_cast c.nonnegative)⟩
  through _ x _ t _ _ := ⟨heat t x,rfl⟩
  endpoint c x h := ⟨_,rfl,advance_sound c x h⟩

/-- Each component of a transverse Fourier shear obeys the one-dimensional heat equation.
Time and space derivatives in this statement are derivatives of real functions. -/
def wave (sine : Bool) (n a t y : ℝ) :=
  a*exp (-(n^2)*t)*(if sine then sin (n*y) else cos (n*y))

theorem wave_heat (sine : Bool) (n a t y : ℝ) :
    deriv (fun s => wave sine n a s y) t = deriv (deriv (wave sine n a t)) y := by
  have time : HasDerivAt (fun s => exp (-(n^2)*s)) (exp (-(n^2)*t) * -(n^2)) t := by
    simpa using (((hasDerivAt_id t).const_mul (-(n^2))).exp)
  have sin' (Y : ℝ) : HasDerivAt (fun z => sin (n*z)) (cos (n*Y)*n) Y := by
    simpa using (((hasDerivAt_id Y).const_mul n).sin)
  have cos' (Y : ℝ) : HasDerivAt (fun z => cos (n*z)) (-sin (n*Y)*n) Y := by
    simpa using (((hasDerivAt_id Y).const_mul n).cos)
  cases sine
  · have dx : deriv (wave false n a t) = fun Y => (a*exp (-(n^2)*t)) * (-sin (n*Y)*n) :=
      funext fun Y => ((cos' Y).const_mul _).deriv
    rw [dx]
    have dxx : HasDerivAt (fun Y => a*exp (-(n^2)*t)*(-sin (n*Y)*n))
        (a*exp (-(n^2)*t)*(-(cos (n*y)*n)*n)) y :=
      (((sin' y).neg.mul_const n).const_mul _)
    rw [show deriv (fun s => wave false n a s y) t = _ from ((time.const_mul a).mul_const (cos (n*y))).deriv,
      dxx.deriv]
    ring
  · have dx : deriv (wave true n a t) = fun Y => (a*exp (-(n^2)*t)) * (cos (n*Y)*n) :=
      funext fun Y => ((sin' Y).const_mul _).deriv
    rw [dx]
    rw [show deriv (fun s => wave true n a s y) t = _ from ((time.const_mul a).mul_const (sin (n*y))).deriv,
      (((cos' y).mul_const n).const_mul _).deriv]
    ring

end
end Toromi.HeatHandoff
