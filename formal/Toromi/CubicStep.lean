import Toromi.ProducedMode

namespace Toromi.CubicStep
open ProducedMode

/-- A public physical clock and an upper bound on analytic Fourier mass. -/
structure Clock where
  time : ℚ
  mass : ℚ
  deriving DecidableEq, Repr

def finish := tau + tau^3
def legal (p : Clock) := 0 ≤ p.time ∧ p.time ≤ finish ∧ 16 ≤ p.mass
def duration (p : Clock) := min (tau/4) (min (finish-p.time) (1/(64*p.mass^2)))
def next (p : Clock) : Clock := ⟨p.time+duration p, 2*p.mass⟩

theorem positive {p : Clock} (ok : legal p) (openWindow : p.time < finish) :
    0 < duration p := by
  have m : 0 < p.mass := by linarith only [ok.2.2]
  exact lt_min (by decide +kernel) (lt_min (sub_pos.mpr openWindow)
    (one_div_pos.mpr (mul_pos (by norm_num) (sq_pos_of_pos m))))

theorem budget {p : Clock} (ok : legal p) :
    0 ≤ duration p ∧ p.time+duration p ≤ finish ∧ duration p ≤ 1/(64*p.mass^2) := by
  unfold duration
  refine ⟨le_min (by decide +kernel) (le_min (sub_nonneg.mpr ok.2.1)
    (one_div_nonneg.mpr (mul_nonneg (by norm_num) (sq_nonneg _)))),?_,?_⟩
  · linarith only [(min_le_right (tau/4) _).trans (min_le_left (finish-p.time) (1/(64*p.mass^2)))]
  · exact (min_le_right _ _).trans (min_le_right _ _)

theorem next_legal {p : Clock} (ok : legal p) : legal (next p) :=
  ⟨add_nonneg ok.1 (budget ok).1,(budget ok).2.1,by change 16 ≤ 2*p.mass; linarith only [ok.2.2]⟩

def first : Clock := ⟨tau/2,16⟩

theorem concrete :
    legal first ∧
    duration first = tau/4 ∧ next first = ⟨3*tau/4,32⟩ ∧
    duration (next first) = tau/4 ∧ next (next first) = ⟨tau,64⟩ ∧
    duration (next (next first)) = tau^3 ∧ next (next (next first)) = ⟨finish,128⟩ ∧
    duration (next (next (next first))) = 0 := by
  unfold legal
  decide +kernel

end Toromi.CubicStep
