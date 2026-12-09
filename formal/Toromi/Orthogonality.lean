import Toromi.Interpretation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Fourier coefficient extraction with three ordinary integrals on [0,2π].
Each integration divides by 2π. Duplicate list entries are accumulated by
the same coefficient lookup as in the exact arithmetic core. -/

namespace Toromi.Interpretation
open Real MeasureTheory intervalIntegral
noncomputable section

def embed (c : Gaussian) : ℂ := ⟨(c.re : ℝ), (c.im : ℝ)⟩

def mean1 (f : ℝ → ℂ) : ℂ :=
  (∫ t in (0 : ℝ)..2 * π, f t) / (2 * (π : ℂ))

/-- Normalized integral against exp(−ik·x) on the 2π-periodic cube. -/
def fourierCoeff (f : ℝ → ℝ → ℝ → ℂ) (k : Wave) : ℂ :=
  mean1 fun x => mean1 fun y => mean1 fun z =>
    f x y z * Complex.exp (-((angle k x y z : ℂ) * Complex.I))

private def character (n : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (((n : ℂ) * Complex.I) * (t : ℂ))

private def delta (n : ℤ) : ℂ := if n = 0 then 1 else 0

private theorem mean_character (n : ℤ) : mean1 (character n) = delta n := by
  by_cases h : n = 0
  · subst n
    simp [mean1, character, delta, Real.pi_ne_zero]
  · have hn : (n : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr h) Complex.I_ne_zero
    have period : (n : ℂ) * Complex.I * (2 * (π : ℂ)) = n * (2 * π * Complex.I) := by ring
    simp [mean1, character, delta, h, integral_exp_mul_complex hn, period,
      Complex.exp_int_mul_two_pi_mul_I]

private theorem mean_list {A : Type} (l : List A) (c : A → ℂ) (n : A → ℤ) :
    mean1 (fun t => (l.map fun a => c a * character (n a) t).sum) =
      (l.map fun a => c a * delta (n a)).sum := by
  have cont (v : List A) : Continuous fun t => (v.map fun a => c a * character (n a) t).sum := by
    induction v with
    | nil => exact continuous_const
    | cons a as ih =>
      change Continuous fun t => c a * character (n a) t + _
      exact (continuous_const.mul (by unfold character; fun_prop)).add ih
  induction l with
  | nil => simp [mean1]
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih, ← mean_character]
    unfold mean1
    rw [intervalIntegral.integral_add (f := fun t => c a * character (n a) t)
      (g := fun t => (as.map fun i => c i * character (n i) t).sum)
      ((continuous_const.mul (by unfold character; fun_prop) :
        Continuous (fun t => c a * character (n a) t)).intervalIntegrable _ _)
      ((cont as).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
    ring

private theorem demodulated (u : Poly) (j : Fin 3) (k : Wave) (x y z : ℝ) :
    synth u j x y z * Complex.exp (-((angle k x y z : ℂ) * Complex.I)) =
      (u.map fun m => embed (component j m.v) *
        character (m.k.x-k.x) x * character (m.k.y-k.y) y * character (m.k.z-k.z) z).sum := by
  induction u with
  | nil => simp [synth]
  | cons m ms ih =>
    change (embed (component j m.v) * Complex.exp ((angle m.k x y z : ℂ) * Complex.I) +
      synth ms j x y z) * _ = _ + _
    rw [add_mul, ih]
    congr 1
    simp only [character, mul_assoc, ← Complex.exp_add]
    congr 2
    unfold angle
    push_cast
    ring

private theorem volume_mean {A : Type} (l : List A) (c : A → ℂ) (a b d : A → ℤ) :
    (mean1 fun x => mean1 fun y => mean1 fun z =>
      (l.map fun i => c i * character (a i) x * character (b i) y * character (d i) z).sum) =
      (l.map fun i => c i * delta (d i) * delta (b i) * delta (a i)).sum := by
  have inner (x y : ℝ) :
      (mean1 fun z =>
        (l.map fun i => c i * character (a i) x * character (b i) y * character (d i) z).sum) =
      (l.map fun i => c i * delta (d i) * character (a i) x * character (b i) y).sum := by
    rw [mean_list]
    congr 1
    apply List.map_congr_left
    intros
    ring
  have middle (x : ℝ) :
      (mean1 fun y =>
        (l.map fun i => c i * delta (d i) * character (a i) x * character (b i) y).sum) =
      (l.map fun i => c i * delta (d i) * delta (b i) * character (a i) x).sum := by
    rw [mean_list]
    congr 1
    apply List.map_congr_left
    intros
    ring
  simp only [inner, middle, mean_list]

private theorem embed_component_add (j : Fin 3) (u v : Vec) :
    embed (component j (u.plus v)) = embed (component j u) + embed (component j v) := by
  unfold component
  split <;> first | split | skip
  all_goals
    apply Complex.ext <;> simp [Vec.plus, Gaussian.plus, embed]

/-- Pointwise equality with the coefficient returned by the arithmetic core.
All signed lattice keys and all three components are quantified. -/
theorem fourierCoeff_synth (u : Poly) (j : Fin 3) (k : Wave) :
    fourierCoeff (fun x y z => synth u j x y z) k = embed (component j (coeff u k)) := by
  unfold fourierCoeff
  simp only [demodulated, volume_mean]
  induction u with
  | nil =>
    unfold coeff
    simp [component, Vec.zero, Gaussian.zero, embed]
    rfl
  | cons m ms ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have lookup : coeff (m :: ms) k = if m.k = k then m.v.plus (coeff ms k) else coeff ms k := rfl
    rw [lookup]
    by_cases same : m.k = k
    · simp [same, delta, embed_component_add]
    · have coordinates : m.k.x ≠ k.x ∨ m.k.y ≠ k.y ∨ m.k.z ≠ k.z := by
        by_contra! all
        exact same (Wave.ext all.1 all.2.1 all.2.2)
      rcases coordinates with hx | hy | hz <;> simp_all [delta, sub_eq_zero]

theorem vertical_acceleration_coefficient (positive : Bool) (k : Wave) :
    fourierCoeff (fun x y _ => (verticalRhs shear (scalar (PhasePair.sign positive : ℝ)) x y : ℂ)) k =
      embed (coeff (rhs 1 (PhasePair.input positive)) k).z := by
  have pointwise (x y z : ℝ) := (rhs_synthesis positive x y z).2.2.symm
  calc _ = fourierCoeff (fun x y z => synth (rhs 1 (PhasePair.input positive)) 2 x y z) k :=
        congrArg (fun f => fourierCoeff f k) (funext fun x => funext fun y => funext fun z => pointwise x y z)
       _ = _ := fourierCoeff_synth _ 2 k

/-- Cosine and sine quadratures read by integrating the physical RHS. -/
theorem acceleration_amplitudes (positive : Bool) :
    let f := fun x y (_ : ℝ) => (verticalRhs shear (scalar (PhasePair.sign positive : ℝ)) x y : ℂ)
    2 * (fourierCoeff f PhasePair.sumKey).re = (if positive then -6 else 2) ∧
      -2 * (fourierCoeff f PhasePair.newKey).im = 4 := by
  dsimp only
  rw [vertical_acceleration_coefficient, vertical_acceleration_coefficient]
  have c := (PhasePair.rates positive).1
  have s := (PhasePair.rates positive).2.2.1
  unfold PhasePair.cosine at c
  unfold PhasePair.newSine at s
  dsimp only [embed]
  cases positive <;> simp only [Bool.false_eq_true, ↓reduceIte] at c s ⊢ <;>
    constructor <;> first | exact_mod_cast c | exact_mod_cast s

/-- A convolution whose first component is the physical bilinear dot product.
For two real fields its spatial mean gives their kinetic pairing. -/
private def dotDensity (u v : Poly) : Poly :=
  convolution (fun p q => ⟨dot p.v q.v, .zero, .zero⟩) u v

private def waveFactor (k : Wave) (x y z : ℝ) := Complex.exp ((angle k x y z : ℂ) * Complex.I)
private theorem waveFactor_plus (p q : Wave) (x y z : ℝ) :
    waveFactor (p.plus q) x y z = waveFactor p x y z * waveFactor q x y z := by
  rw [waveFactor, waveFactor, waveFactor, ← Complex.exp_add]
  congr 1
  unfold angle Wave.plus
  push_cast
  ring

private theorem embed_dot (v w : Vec) :
    embed (dot v w) = embed v.x * embed w.x + embed v.y * embed w.y + embed v.z * embed w.z := by
  apply Complex.ext <;> simp [embed, dot, Gaussian.times, Gaussian.plus, Complex.mul_re,
    Complex.mul_im]

private theorem synth_cons (m : Mode) (u : Poly) (j : Fin 3) (x y z : ℝ) :
    synth (m :: u) j x y z =
      embed (component j m.v) * waveFactor m.k x y z + synth u j x y z := rfl

private theorem dot_density_synthesis (u v : Poly) (x y z : ℝ) :
    synth (dotDensity u v) 0 x y z =
      synth u 0 x y z * synth v 0 x y z + synth u 1 x y z * synth v 1 x y z +
        synth u 2 x y z * synth v 2 x y z := by
  let row := fun (p : Mode) (qs : Poly) =>
    qs.map fun q => (⟨p.k.plus q.k, ⟨dot p.v q.v, .zero, .zero⟩⟩ : Mode)
  have one (p : Mode) (qs : Poly) : synth (row p qs) 0 x y z =
      embed p.v.x * waveFactor p.k x y z * synth qs 0 x y z +
      embed p.v.y * waveFactor p.k x y z * synth qs 1 x y z +
      embed p.v.z * waveFactor p.k x y z * synth qs 2 x y z := by
    induction qs with
    | nil => simp [row, synth]
    | cons q qs ih =>
      change synth (⟨p.k.plus q.k, ⟨dot p.v q.v, .zero, .zero⟩⟩ :: row p qs) 0 x y z = _
      simp only [synth_cons, ih]
      change embed (dot p.v q.v) * waveFactor (p.k.plus q.k) x y z + _ = _
      rw [embed_dot, waveFactor_plus]
      norm_num [component]
      ring
  induction u with
  | nil => simp [dotDensity, convolution, synth]
  | cons p ps ih =>
    have join : synth (dotDensity (p :: ps) v) 0 x y z =
        synth (row p v) 0 x y z + synth (dotDensity ps v) 0 x y z := by
      simp [dotDensity, convolution, row, synth, List.map_append]
    rw [join, one, ih]
    simp only [synth_cons]
    norm_num [component]
    ring

/-- Normalized spatial integral of two real vector polynomials against each other. -/
private theorem averaged_dot (u v : Poly) :
    fourierCoeff (fun x y z =>
      synth u 0 x y z * synth v 0 x y z + synth u 1 x y z * synth v 1 x y z +
        synth u 2 x y z * synth v 2 x y z) Wave.origin =
      embed (coeff (dotDensity u v) Wave.origin).x := by
  simp_rw [← dot_density_synthesis]
  exact fourierCoeff_synth _ 0 Wave.origin

private theorem density_means (positive : Bool) :
    let u := PhasePair.input positive
    (coeff (dotDensity u u) Wave.origin).x = ⟨33, 0⟩ ∧
    (coeff (dotDensity (diff 0 u) (diff 0 u)) Wave.origin).x = ⟨65/2, 0⟩ ∧
    (coeff (dotDensity (diff 1 u) (diff 1 u)) Wave.origin).x = ⟨1, 0⟩ ∧
    (coeff (dotDensity u (rhs 1 u)) Wave.origin).x = ⟨-67/2, 0⟩ := by
  dsimp only
  rw [PhasePair.rhs_eq]
  cases positive <;> decide +kernel

/-- The normalized spatial integrals of kinetic energy, squared gradient
and kinetic pairing with the unforced acceleration. Spatial derivatives are
real derivatives of the displayed trigonometric velocity components. -/
theorem physical_totals (positive : Bool) :
    let b := scalar (PhasePair.sign positive : ℝ)
    (fourierCoeff (fun x y _ => ((shear x ^ 2 + b x y ^ 2 : ℝ) : ℂ)) Wave.origin).re / 2 = 33 / 2 ∧
    (fourierCoeff (fun x y _ => ((deriv shear x ^ 2 + deriv (fun X => b X y) x ^ 2 : ℝ) : ℂ))
      Wave.origin).re + (fourierCoeff (fun x y _ => ((deriv (b x) y ^ 2 : ℝ) : ℂ)) Wave.origin).re =
        67 / 2 ∧
    (fourierCoeff (fun x y _ => ((shear x * deriv (deriv shear) x + b x y *
      verticalRhs shear b x y : ℝ) : ℂ)) Wave.origin).re = -67 / 2 := by
  let u := PhasePair.input positive
  have en := averaged_dot u u
  have rate := averaged_dot u (rhs 1 u)
  have X := averaged_dot (diff 0 u) (diff 0 u)
  have Y := averaged_dot (diff 1 u) (diff 1 u)
  dsimp only [u] at en rate X Y
  simp only [fun x y z => (input_synthesis positive x y z).1,
    fun x y z => (input_synthesis positive x y z).2.1,
    fun x y z => (input_synthesis positive x y z).2.2, zero_mul, zero_add] at en rate
  simp only [fun x y z => (rhs_synthesis positive x y z).2.1,
    fun x y z => (rhs_synthesis positive x y z).2.2] at rate
  simp only [fun x y z => (gradient_synthesis positive x y z).1.1,
    fun x y z => (gradient_synthesis positive x y z).1.2.1,
    fun x y z => (gradient_synthesis positive x y z).1.2.2, zero_mul, zero_add] at X
  simp only [fun x y z => (gradient_synthesis positive x y z).2.1,
    fun x y z => (gradient_synthesis positive x y z).2.2.1,
    fun x y z => (gradient_synthesis positive x y z).2.2.2, zero_mul, zero_add] at Y
  obtain ⟨e, dx, dy, r⟩ := density_means positive
  dsimp only
  simp only [pow_two, Complex.ofReal_add, Complex.ofReal_mul, en, X, Y, rate, e, dx, dy, r]
  norm_num [embed]

end
end Toromi.Interpretation
