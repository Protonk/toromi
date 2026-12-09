import Toromi.HeatHandoff

namespace Toromi.ShearBall
open Real HeatHandoff

/-- Use the same labelled centers and physical durations as the original updater. -/
def advance (c : Ball) : Ball :=
  ⟨true, if c.dropped then max c.radius 1 else c.radius + 1, by
    split
    · exact c.nonnegative.trans (le_max_left _ _)
    · linarith [c.nonnegative]⟩

theorem schedule :
    durationQ opening = 1/2048 ∧ (advance opening).radius = 5/4 ∧
    durationQ (advance opening) = 1/1024 ∧ advance (advance opening) = advance opening := by
  refine ⟨rfl, by decide +kernel, rfl, ?_⟩
  simp [advance,opening]

noncomputable section

/-- Diffusion damps every amplitude error at least at the first-harmonic rate. -/
theorem difference {t : ℝ} (ht : 0 ≤ t) (z v : ℂ) :
    ‖heat t z - heat t v‖ ≤ exp (-t) * ‖z - v‖ := by
  let E := exp (-t)
  let F := exp (-4*t)
  have order : F ≤ E := exp_le_exp.mpr (by linarith)
  have splitError : heat t z - heat t v =
      (F : ℂ) * (z-v) + ((E-F : ℝ) : ℂ) * ((z-v).re : ℂ) := by
    apply Complex.ext <;> simp only [heat,Complex.sub_re,Complex.sub_im,Complex.add_re,
      Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
      <;> dsimp [E,F] <;> ring
  rw [splitError]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg (exp_pos _).le,
    Complex.norm_of_nonneg (sub_nonneg.mpr order), Complex.norm_real, Real.norm_eq_abs]
  calc _ ≤ F * ‖z-v‖ + (E-F) * ‖z-v‖ :=
         add_le_add le_rfl (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (z-v)) (sub_nonneg.mpr order))
       _ = _ := by dsimp [E]; ring

/-- This bound compares the transported old reference directly with the promised new one. -/
private theorem to_new {t : ℝ} (ht : 0 ≤ t) :
    ‖heat t old - newCenter‖ ≤ 1 ∧ ‖heat t newCenter - newCenter‖ ≤ 1-exp (-t) := by
  have h := exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have le := exp_le_exp.mpr (show -4*t ≤ -t by linarith)
  constructor <;> apply (Complex.norm_le_abs_re_add_abs_im _).trans
  · simp only [heat,old,newCenter,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
      mul_one,sub_zero,abs_of_pos (exp_pos _),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  · simp [heat,newCenter,abs_of_nonpos (sub_nonpos.mpr h)]

/-- Uniform over the incoming ball and every elapsed time, including both endpoints. -/
theorem enclose (c : Ball) {z : ℂ} (hz : compatible c z) {t : ℝ} (ht : 0 ≤ t) :
    compatible (advance c) (heat t z) := by
  have epos := (exp_pos (-t)).le
  have e1 := exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have estimate := norm_sub_le_norm_sub_add_norm_sub (heat t z) (heat t (center c)) newCenter
  have damp := (difference ht z (center c)).trans (mul_le_mul_of_nonneg_left hz epos)
  have bounds := to_new ht
  cases flag : c.dropped
  · simp [center,flag] at estimate
    simp [center,flag] at damp
    simp [compatible,center,advance,flag]
    have r0 : 0 ≤ (c.radius : ℝ) := by exact_mod_cast c.nonnegative
    linarith [mul_le_mul_of_nonneg_right e1 r0, bounds.1]
  · simp [center,flag] at estimate
    simp [center,flag] at damp
    simp only [compatible,advance,flag,if_true,center,Rat.cast_max,Rat.cast_one]
    have weighted := add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left (c.radius : ℝ) 1) epos)
      (mul_le_mul_of_nonneg_left (le_max_right (c.radius : ℝ) 1) (sub_nonneg.mpr e1))
    linarith [bounds.2]

def procedure : Continuation.Procedure ℝ ℂ Ball (fun t x => some (heat t x)) compatible where
  duration := HeatHandoff.procedure.duration
  next := advance
  positive := HeatHandoff.procedure.positive
  realized := HeatHandoff.procedure.realized
  through := HeatHandoff.procedure.through
  endpoint c _ hz := ⟨_, rfl, enclose c hz (HeatHandoff.procedure.positive c).le⟩

/-- Every original next-record consumer can use the tighter ball. -/
theorem refines (c : Ball) {z : ℂ} (h : compatible (advance c) z) :
    compatible (HeatHandoff.advance c) z := by
  cases b : c.dropped <;> simp [compatible,advance,HeatHandoff.advance,center,b] at h ⊢
  · linarith
  · have r0 : 0 ≤ (c.radius : ℝ) := by exact_mod_cast c.nonnegative
    rcases h with h | h <;> linarith

/-- The intermediate record is usable on its own. Composition identifies the second
endpoint with the original datum evolved for the sum of the two durations. -/
theorem two_handoffs {z : ℂ} (hz : compatible opening z) :
    compatible (advance opening) (heat (1/2048) z) ∧
    ∀ s : ℝ, 0 ≤ s → compatible (advance opening) (heat (1/2048+s) z) := by
  have first := enclose opening hz (show (0:ℝ) ≤ 1/2048 by norm_num)
  refine ⟨first, fun s hs => ?_⟩
  rw [heat_append]
  exact schedule.2.2.2 ▸ enclose _ first hs

/-- If all that survived was the current ball around the old center, every bit of
the unit mismatch is necessary. The outward radial point attains the bound. -/
theorem snapshot {r s : ℝ} (hr : 0 ≤ r) :
    (∀ z : ℂ, ‖z-old‖ ≤ r → ‖z-newCenter‖ ≤ s) ↔ r+1 ≤ s := by
  have cost : old-newCenter = Complex.I := by apply Complex.ext <;> norm_num [old,newCenter]
  constructor
  · intro h
    let z := old + (r : ℂ) * Complex.I
    have outer : z-newCenter = ((r+1 : ℝ) : ℂ) * Complex.I := by
      dsimp [z]
      push_cast
      linear_combination cost
    have inner : ‖z-old‖ ≤ r := by simp [z,Real.norm_eq_abs,abs_of_nonneg hr]
    have claim := h z inner
    rwa [outer, norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg (by linarith)] at claim
  · intro h z hz
    have tri := norm_sub_le_norm_sub_add_norm_sub z old newCenter
    rw [cost,Complex.norm_I] at tri
    linarith

end
end Toromi.ShearBall
