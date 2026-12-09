import Toromi.Collision
import Toromi.HeatHandoff

namespace Toromi.ContinueReview
open Collision HeatHandoff

/-- Use the actual discarded harmonic and the incoming record's switch radius. -/
def pays (offered : ℚ) : Bool :=
  let prior := opening.radius + 512*durationQ opening
  decide (prior ≤ offered ∧ hsq 3 removed ≤ (offered-prior)^2)

theorem switch_review :
    pays (advance opening).radius = true ∧
    pays (opening.radius + 512*durationQ opening) = false := by decide +kernel

/-- For the snapshot at the switch the signed headroom alone suffices once the
unit length has been certified from the discarded Fourier coefficients. -/
theorem pays_iff (offered : ℚ) : pays offered = true ↔ 3/2 ≤ offered := by
  have prior : opening.radius + 512*durationQ opening = 1/2 := by decide +kernel
  have cost : hsq 3 removed = 1 := by decide +kernel
  simp only [pays,prior,cost,decide_eq_true_eq]
  constructor
  · rintro ⟨h,hsq⟩
    by_contra! small
    nlinarith [mul_pos (show 0 < 3/2-offered by linarith)
      (show 0 < offered+1/2 by linarith)]
  · intro h
    constructor
    · linarith
    · nlinarith [mul_nonneg (show 0 ≤ offered-3/2 by linarith)
        (show 0 ≤ offered+1/2 by linarith)]

/-- A smooth perturbation inside the unrestricted opening ball. Its mixed mode
already disagrees with componentwise heat in the initial unforced vector field. -/
theorem mixed_mode :
    let p := cosWave 1 0 0 0 (1/8)
    let u := Sparse.merge oldCenter p
    let k : Wave := ⟨1,1,0⟩
    isReal u = true ∧ isSolenoidal u = true ∧ meanZero u = true ∧
    hsq 3 p = 1/128 ∧ coeff u k = .zero ∧
    coeff (laplacian 1 u) k = .zero ∧ (coeff (rhs 1 u) k).z = ⟨0,-1/32⟩ := by
  decide +kernel

/-- The minus collision delays low velocity by one derivative at viscosity one.
Take the low part only after forming both ordered terms of the full second jet. -/
theorem low_second (positive : Bool) :
    let u := Collision.input true positive
    low (ThreeShear.second 1 u (ThreeShear.first 1 u)) =
      sinWave 1 0 (if positive then -12 else -4) := by
  cases positive <;> decide +kernel

/-- For the two contributions to the positive low Fourier coefficient, the energy
query reads a relative phase. The factor 1/16 includes both sine-to-Fourier factors. -/
theorem phase_energy (a h j : ℂ) (ha : Complex.normSq a = 1)
    (hh : Complex.normSq h = 1) (hj : Complex.normSq j = 1) :
    Complex.normSq (j * star h + h * star a) / 16 =
      (1 + (j * a * (star h)^2).re) / 8 := by
  rw [Complex.normSq_add]
  have cross : j * star h * star (h * star a) = j * a * (star h)^2 := by
    rw [star_mul,star_star]
    ring
  change (Complex.normSq (j * star h) + Complex.normSq (h * star a) +
    2 * (j * star h * star (h * star a)).re) / 16 = _
  have normStar (z : ℂ) : Complex.normSq (star z) = Complex.normSq z := Complex.normSq_conj z
  simp only [Complex.normSq_mul,normStar,ha,hh,hj,cross]
  ring

end Toromi.ContinueReview
