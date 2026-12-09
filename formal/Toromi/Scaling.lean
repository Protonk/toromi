import Toromi.Handoff
import Mathlib.Algebra.Ring.Periodic

namespace Toromi.Scaling
noncomputable section

def pull (amplitude origin scale : ℝ) (f : ℝ → ℝ) (y : ℝ) :=
  amplitude * f (origin + scale*y)

/-- Restriction to each physical coordinate line; the other coordinates are held fixed. -/
theorem first (a b c y : ℝ) (f : ℝ → ℝ) (h : DifferentiableAt ℝ f (b+c*y)) :
    deriv (pull a b c f) y = a*c*deriv f (b+c*y) := by
  have d := h.hasDerivAt.comp y (((hasDerivAt_id y).const_mul c).const_add b)
  have eq : HasDerivAt (pull a b c f) (a*(deriv f (b+c*y)*(c*1))) y := d.const_mul a
  rw [eq.deriv]
  ring

theorem second (a b c y : ℝ) (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hd : DifferentiableAt ℝ (deriv f) (b+c*y)) :
    deriv (deriv (pull a b c f)) y = a*c^2*deriv (deriv f) (b+c*y) := by
  have eq : deriv (pull a b c f) = pull (a*c) b c (deriv f) :=
    funext fun Y => first a b c Y f (hf _)
  rw [eq,first _ _ _ _ _ hd]
  ring

/-- Momentum component at a point. The entries are the physical derivatives along
coordinate lines; first and second give their factors under the affine pullback. -/
def momentum (ν dt dp : ℝ) (u dx dxx : Fin 3 → ℝ) :=
  dt + (∑ j, u j * dx j) + dp - ν * ∑ j, dxx j

theorem equation (ν ell dt dp : ℝ) (u dx dxx : Fin 3 → ℝ) :
    momentum ν (ell*ell^2*dt) (ell^2*ell*dp) (fun j => ell*u j)
      (fun j => ell*ell*dx j) (fun j => ell*ell^2*dxx j) =
      ell^3*momentum ν dt dp u dx dxx := by
  simp only [momentum, Fin.sum_univ_three]
  ring

theorem divergence (ell : ℝ) (diagonal : Fin 3 → ℝ) :
    (∑ j, ell*ell*diagonal j) = ell^2*∑ j, diagonal j := by
  rw [← Finset.mul_sum,pow_two]

theorem period {f : ℝ → ℝ} {period : ℝ} (h : Function.Periodic f period)
    (a b ell : ℝ) (positive : 0 < ell) :
    Function.Periodic (pull a b ell f) (period/ell) := by
  intro y
  unfold pull
  rw [show b+ell*(y+period/ell) = b+ell*y+period by field_simp; ring, h]

/-- A fixed spectral cutoff commutes with viscosity. The unresolved term is signed
explicitly when A denotes positive projected advection. -/
theorem feedback {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (P : V →+ W) (visc nonlinear resolved : V) :
    P (visc - nonlinear) = P visc - P resolved - P (nonlinear - resolved) := by
  simp only [map_sub]
  abel

end
end Toromi.Scaling
