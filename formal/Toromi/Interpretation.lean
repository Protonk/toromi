import Toromi.PhasePair
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Physical-space check of the phase pair on the periodic cover. All spatial
derivatives below are mathlib derivatives of real functions. Time derivatives
at the initial instant are from the right. -/

namespace Toromi.Interpretation

open Real Set
noncomputable section

def shear (x : ℝ) : ℝ := 8 * cos x

def scalar (σ x y : ℝ) : ℝ := σ * sin y + cos (x + y)

/-- The vertical component of Δu − (u·∇)u for a triangular velocity. -/
def verticalRhs (a : ℝ → ℝ) (b : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (deriv (fun X => b X y)) x + deriv (deriv (b x)) y - a x * deriv (b x) y

def verticalOutput (σ x y : ℝ) : ℝ :=
  (4 - σ) * sin y + (-2 - 4 * σ) * cos (x + y) -
    4 * σ * cos (x - y) + 4 * sin (2 * x + y)

private theorem shear_deriv (x : ℝ) : deriv shear x = -(8 * sin x) := by
  change deriv (fun u : ℝ => 8 * cos u) x = _
  simp

theorem shear_laplacian (x : ℝ) : deriv (deriv shear) x = -8 * cos x := by
  rw [show deriv shear = fun X => -(8 * sin X) from funext shear_deriv]
  simp

private theorem scalar_x (σ x y : ℝ) :
    HasDerivAt (fun X => scalar σ X y) (-sin (x + y)) x := by
  simpa [scalar] using
    ((((hasDerivAt_id x).add_const y).cos).const_add (σ * sin y))

private theorem scalar_y (σ x y : ℝ) :
    HasDerivAt (scalar σ x) (σ * cos y - sin (x + y)) y := by
  change HasDerivAt (fun Y => σ * sin Y + cos (x + Y)) _ y
  simpa only [id_eq, mul_one, sub_eq_add_neg] using
    (((Real.hasDerivAt_sin y).const_mul σ).fun_add ((hasDerivAt_id y).const_add x).cos)

theorem vertical_rhs (σ x y : ℝ) :
    verticalRhs shear (scalar σ) x y = verticalOutput σ x y := by
  have dx : deriv (fun X => scalar σ X y) = fun X => -sin (X + y) :=
    funext fun X => (scalar_x σ X y).deriv
  have dy : deriv (scalar σ x) = fun Y => σ * cos Y - sin (x + Y) :=
    funext fun Y => (scalar_y σ x Y).deriv
  have dxx : deriv (fun X => -sin (X + y)) x = -cos (x + y) := by
    simp
  have dyy : deriv (fun Y => σ * cos Y - sin (x + Y)) y =
      -(σ * sin y) - cos (x + y) := by
    simpa only [id_eq, mul_one, mul_neg] using (((Real.hasDerivAt_cos y).const_mul σ).fun_sub
      ((hasDerivAt_id y).const_add x).sin).deriv
  unfold verticalRhs
  rw [dx, dy, dxx, dyy]
  have cc := Real.two_mul_cos_mul_cos x y
  have sc := Real.two_mul_sin_mul_cos (x + y) x
  rw [show x + y - x = y by ring, show x + y + x = 2 * x + y by ring] at sc
  unfold shear verticalOutput
  linear_combination (4 : ℝ) * sc - (4 * σ) * cc

/-- Coordinates on the periodic cover, in radians. -/
def angle (k : Wave) (x y z : ℝ) : ℝ := k.x * x + k.y * y + k.z * z

private theorem angle_neg (k : Wave) (x y z : ℝ) :
    angle k.neg x y z = -angle k x y z := by
  simp [angle, Wave.neg]
  ring

def component (j : Fin 3) (v : Vec) : Gaussian :=
  if j.val = 0 then v.x else if j.val = 1 then v.y else v.z

private theorem component_conj (j : Fin 3) (v : Vec) :
    component j v.conj = (component j v).conj := by
  unfold component
  split <;> first | rfl | split <;> rfl

/-- The signed finite Fourier series, component by component, with exp(+ik·x). -/
def synth (u : Poly) (j : Fin 3) (x y z : ℝ) : ℂ :=
  (u.map fun m =>
    let c := component j m.v
    (⟨(c.re : ℝ), (c.im : ℝ)⟩ : ℂ) *
      Complex.exp ((angle m.k x y z : ℂ) * Complex.I)).sum

private theorem synth_append (u v : Poly) (j : Fin 3) (x y z : ℝ) :
    synth (u ++ v) j x y z = synth u j x y z + synth v j x y z := by
  simp [synth]

/-- This equality takes place in ℂ, and proves reality of each paired term. -/
private theorem synth_pair (k : Wave) (v : Vec) (j : Fin 3) (x y z : ℝ) :
    synth (PhasePair.pair k v) j x y z =
      ((2 * ((component j v).re * cos (angle k x y z) -
            (component j v).im * sin (angle k x y z)) : ℝ) : ℂ) := by
  simp only [synth, PhasePair.pair, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, component_conj, Complex.exp_ofReal_mul_I]
  rw [angle_neg]
  apply Complex.ext <;>
    simp [Gaussian.conj, Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re,
      Complex.sin_ofReal_re] <;> ring

theorem input_synthesis (positive : Bool) (x y z : ℝ) :
    synth (PhasePair.input positive) 0 x y z = 0 ∧
    synth (PhasePair.input positive) 1 x y z = (shear x : ℂ) ∧
    synth (PhasePair.input positive) 2 x y z =
      (scalar (PhasePair.sign positive : ℝ) x y : ℂ) := by
  cases positive <;> refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [PhasePair.input, synth_append, synth_pair, component, angle,
      PhasePair.ex, PhasePair.ey, PhasePair.sumKey, PhasePair.cosY, PhasePair.cosZ,
      PhasePair.sinZ, Gaussian.zero, PhasePair.sign, shear, scalar] <;> ring

theorem rhs_synthesis (positive : Bool) (x y z : ℝ) :
    synth (rhs 1 (PhasePair.input positive)) 0 x y z = 0 ∧
    synth (rhs 1 (PhasePair.input positive)) 1 x y z = ((deriv (deriv shear) x : ℝ) : ℂ) ∧
    synth (rhs 1 (PhasePair.input positive)) 2 x y z =
      (verticalRhs shear (scalar (PhasePair.sign positive : ℝ)) x y : ℂ) := by
  rw [PhasePair.rhs_eq, shear_laplacian, vertical_rhs]
  cases positive <;> refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [PhasePair.acceleration, synth_append, synth_pair, component, angle,
      PhasePair.ex, PhasePair.ey, PhasePair.sumKey, PhasePair.diffKey, PhasePair.newKey,
      PhasePair.cosY, PhasePair.cosZ, PhasePair.sinZ, Gaussian.zero,
      PhasePair.sign, verticalOutput, sub_eq_add_neg] <;> ring

/-- The two nonzero spatial derivatives of the real velocity, evaluated with
the same Fourier differentiation operation as the arithmetic clients. -/
theorem gradient_synthesis (positive : Bool) (x y z : ℝ) :
    let u := PhasePair.input positive
    let b := scalar (PhasePair.sign positive : ℝ)
    (synth (diff 0 u) 0 x y z = 0 ∧
     synth (diff 0 u) 1 x y z = ((deriv shear x : ℝ) : ℂ) ∧
     synth (diff 0 u) 2 x y z = ((deriv (fun X => b X y) x : ℝ) : ℂ)) ∧
    (synth (diff 1 u) 0 x y z = 0 ∧ synth (diff 1 u) 1 x y z = 0 ∧
     synth (diff 1 u) 2 x y z = ((deriv (b x) y : ℝ) : ℂ)) := by
  have dx : diff 0 (PhasePair.input positive) =
      PhasePair.pair PhasePair.ex ⟨.zero, ⟨0, 4⟩, .zero⟩ ++
      PhasePair.pair PhasePair.ey .zero ++ PhasePair.pair PhasePair.sumKey (PhasePair.sinZ (-1)) := by
    cases positive <;> decide +kernel
  have dy : diff 1 (PhasePair.input positive) =
      PhasePair.pair PhasePair.ex .zero ++ PhasePair.pair PhasePair.ey (PhasePair.cosZ (PhasePair.sign positive)) ++
      PhasePair.pair PhasePair.sumKey (PhasePair.sinZ (-1)) := by
    cases positive <;> decide +kernel
  dsimp only
  rw [dx, dy, shear_deriv, (scalar_x _ _ _).deriv, (scalar_y _ _ _).deriv]
  cases positive <;> refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    norm_num [synth_append, synth_pair, component, angle, PhasePair.ex, PhasePair.ey, PhasePair.sumKey,
      PhasePair.sinZ, PhasePair.cosZ, Gaussian.zero, Vec.zero, PhasePair.sign] <;> ring

/-- At a smooth triangular solution's initial time, the horizontal and
vertical momentum equations include the derivatives of its periodic
pressure. In each equation the velocity and its evolution are independent
of one periodic coordinate. Rolle's theorem removes that pressure derivative
by evaluating the same equation on a suitable slice. -/
theorem triangular_initial_acceleration
    (σ : ℝ) (a : ℝ → ℝ → ℝ) (b p : ℝ → ℝ → ℝ → ℝ)
    (initialA : a 0 = shear) (initialB : b 0 = scalar σ)
    (regY : ∀ x z, Differentiable ℝ (fun y => p x y z))
    (regZ : ∀ x y, Differentiable ℝ (p x y))
    (perY : ∀ x z, Function.Periodic (fun y => p x y z) (2 * π))
    (perZ : ∀ x y, Function.Periodic (p x y) (2 * π))
    (momentumY : ∀ x y z, HasDerivWithinAt (fun t => a t x)
      (deriv (deriv (a 0)) x - deriv (fun Y => p x Y z) y) (Ici 0) 0)
    (momentumZ : ∀ x y z, HasDerivWithinAt (fun t => b t x y)
      (verticalRhs (a 0) (b 0) x y - deriv (p x y) z) (Ici 0) 0)
    (x y : ℝ) :
    HasDerivWithinAt (fun t => a t x) (-8 * cos x) (Ici 0) 0 ∧
    HasDerivWithinAt (fun t => b t x y) (verticalOutput σ x y) (Ici 0) 0 := by
  have period_pos : 0 < 2 * π := mul_pos (by norm_num) Real.pi_pos
  have hY : p x 0 0 = p x (2 * π) 0 := by simpa using (perY x 0 0).symm
  have hZ : p x y 0 = p x y (2 * π) := by simpa using (perZ x y 0).symm
  obtain ⟨Y, _, hY'⟩ := exists_deriv_eq_zero period_pos (regY x 0).continuous.continuousOn hY
  obtain ⟨Z, _, hZ'⟩ := exists_deriv_eq_zero period_pos (regZ x y).continuous.continuousOn hZ
  constructor
  · simpa only [initialA, shear_laplacian, hY', sub_zero] using momentumY x Y 0
  · simpa only [initialA, initialB, vertical_rhs, hZ', sub_zero] using momentumZ x y Z

end

end Toromi.Interpretation
