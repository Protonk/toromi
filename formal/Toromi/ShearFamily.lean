import Toromi.ThreeShear
namespace Toromi.ThreeShear

def mixedRaw (m : ℤ) := realVec (-(m:ℚ)/4) (-(m:ℚ)/4) (-1/4)
def mixedProjected (m : ℤ) : Vec :=
  (realVec (-(m:ℚ)) (-(m:ℚ)) 2).scale (((m:ℚ)^2-1)/(4*((m:ℚ)^2+2)))

theorem family_projection (m : ℤ) : leray (target m) (mixedRaw m) = mixedProjected m := by
  have h : target m ≠ .origin := by simp [target, Wave.origin]
  have hd : (1 : ℚ) + 1 + (m:ℚ)^2 ≠ 0 := by positivity
  rw [leray, if_neg h]
  ext <;> simp [mixedRaw, mixedProjected, target, realVec, Wave.sq, Vec.plus, Vec.scale,
    dotK, longitudinal, Gaussian.scale, Gaussian.plus] <;> field_simp <;> ring

private theorem empty_coeff (k : Wave) : coeff [] k = .zero := rfl

/-- Expand the six signed input rows. The output key is tested before the
vector arithmetic, so only the resonant ordered products reach the last step. -/
local macro "at_mixed" m:ident : tactic =>
  `(tactic| (
    have h0 : (0:ℤ) ≠ $m := by omega
    have hn : -$m ≠ $m := by omega
    simp [rhsRaw, add, convolution, project, nonlinear, laplacian, input, target, Wave.plus,
      Sparse.at_cons, empty_coeff, h0, hn, plus_zero, Wave.mk.injEq, List.flatMap_cons]
    all_goals ext <;> simp [advect, leray, Wave.origin, realVec, Vec.mul, Vec.plus, dotK,
      longitudinal, Gaussian.plus, Gaussian.scale, Gaussian.times, Wave.mk.injEq] <;> ring))

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem input_absent (m : ℤ) : coeff (input m) (target m) = .zero := by
  simp [input, target, Sparse.at_cons, empty_coeff, Wave.mk.injEq]

theorem first_absent (m : ℤ) (hm : 0 < m) (ν : ℚ) :
    coeff (rhsRaw ν (input m)) (target m) = .zero := by at_mixed m

theorem raw_left (m : ℤ) (hm : 0 < m) (ν : ℚ) :
    coeff (convolution advect (rhsRaw ν (input m)) (input m)) (target m) =
      realVec (-(m:ℚ)/8) (-(m:ℚ)/8) (-1/8) := by at_mixed m

theorem raw_right (m : ℤ) (hm : 0 < m) (ν : ℚ) :
    coeff (convolution advect (input m) (rhsRaw ν (input m))) (target m) =
      realVec (-(m:ℚ)/8) (-(m:ℚ)/8) (-1/8) := by at_mixed m

/-- Uncompressed second derivative. Every Laplacian and ordered convolution
summand is retained, including repeated keys and zero terms. -/
def secondRaw (ν : ℚ) (a : Poly) : Poly :=
  let d := rhsRaw ν a
  add (laplacian ν d) (add (project (convolution advect d a)) (project (convolution advect a d)))

theorem family_derivative (m : ℤ) (hm : 0 < m) (ν : ℚ) :
    coeff (secondRaw ν (input m)) (target m) = mixedProjected m := by
  simp only [secondRaw, coeff_add, coeff_laplacian, first_absent m hm, coeff_project,
    raw_left m hm, raw_right m hm, ← leray_linear]
  have halfsum : (realVec (-(m:ℚ)/8) (-(m:ℚ)/8) (-1/8)).plus
      (realVec (-(m:ℚ)/8) (-(m:ℚ)/8) (-1/8)) = mixedRaw m := by
    ext <;> simp [realVec, Vec.plus, Gaussian.plus, mixedRaw] <;> ring
  have hz (t : ℚ) : Vec.zero.scale t = .zero := by
    ext <;> simp [Vec.zero, Gaussian.zero, Vec.scale, Gaussian.scale]
  rw [halfsum, hz, zero_plus, family_projection]

end Toromi.ThreeShear
