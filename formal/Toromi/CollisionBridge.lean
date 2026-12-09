import Toromi.Collision
import Toromi.Orthogonality

namespace Toromi.CollisionBridge
open Toromi.Interpretation
open Real Filter
open scoped Topology
noncomputable section

/-- Exact two-dimensional reduction on the periodic cover. The horizontal velocity is
d cos(h·x), the vertical scalar is g. The pressure has zero gradient when d·h=0. -/
def cosine (a b x y : ℝ) := cos (a*x+b*y)
private theorem derivative_cos (a b x y : ℝ) :
    HasDerivAt (fun X => cosine a b X y) (-sin (a*x+b*y)*a) x ∧
    HasDerivAt (fun Y => cosine a b x Y) (-sin (a*x+b*y)*b) y := by
  constructor
  · simpa [cosine] using ((((hasDerivAt_id x).const_mul a).add_const (b*y)).cos)
  · simpa [cosine] using ((((hasDerivAt_id y).const_mul b).const_add (a*x)).cos)

def direction (d e : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) :=
  d*deriv (fun X => f X y) x + e*deriv (f x) y

theorem transport_cos (d e a b x y : ℝ) :
    direction d e (cosine a b) x y = -(d*a+e*b)*sin (a*x+b*y) := by
  obtain ⟨dx,dy⟩ := derivative_cos a b x y
  rw [direction, dx.deriv, dy.deriv]
  ring

theorem lap_cos (a b x y : ℝ) :
    deriv (deriv (fun X => cosine a b X y)) x + deriv (deriv (cosine a b x)) y =
    -(a^2+b^2)*cosine a b x y := by
  rw [show deriv (fun X => cosine a b X y) = _ from funext fun X => (derivative_cos a b X y).1.deriv,
    show deriv (cosine a b x) = _ from funext fun Y => (derivative_cos a b x Y).2.deriv]
  have dx : HasDerivAt (fun X => -sin (a*X+b*y)*a) (-(cos (a*x+b*y)*a)*a) x := by
    simpa using (((((hasDerivAt_id x).const_mul a).add_const (b*y)).sin.neg).mul_const a)
  have dy : HasDerivAt (fun Y => -sin (a*x+b*Y)*b) (-(cos (a*x+b*y)*b)*b) y := by
    simpa using (((((hasDerivAt_id y).const_mul b).const_add (a*x)).sin.neg).mul_const b)
  rw [dx.deriv,dy.deriv,cosine]
  ring

theorem two_physical (s x y : ℝ) :
    -(s*cosine 1 1 x y)*direction 1 (-1) (cosine 2 1) x y =
    s/2*(sin (3*x+2*y)+sin x) := by
  rw [transport_cos,cosine]
  have h := Real.two_mul_sin_mul_cos (2*x+y) (x+y)
  rw [show 2*x+y+(x+y)=3*x+2*y by ring, show 2*x+y-(x+y)=x by ring] at h
  simp only [one_mul] at *
  linear_combination (s/2)*h

theorem three_physical (s x y : ℝ) :
    -cosine 2 1 x y*(direction 1 (-2) (cosine 3 1) x y +
      s*direction 1 (-2) (cosine 1 1) x y) =
    (sin (5*x+2*y)-s*sin (3*x+2*y)+(1+s)*sin x)/2 := by
  simp only [transport_cos,cosine,one_mul]
  have a := Real.two_mul_sin_mul_cos (3*x+y) (2*x+y)
  have b := Real.two_mul_sin_mul_cos (x+y) (2*x+y)
  rw [show 3*x+y+(2*x+y)=5*x+2*y by ring, show 3*x+y-(2*x+y)=x by ring] at a
  rw [show x+y+(2*x+y)=3*x+2*y by ring, show x+y-(2*x+y) = -x by ring, Real.sin_neg] at b
  linear_combination a/2 - s*b/2

private def sinePair (a b : ℤ) (c : ℚ) :=
  Collision.pair ⟨a,b,0⟩ ⟨.zero,.zero,⟨0,-c/2⟩⟩

private def rows (three b : Bool) : Poly :=
  let s := Collision.sign b
  if three then sinePair 1 0 ((1+s)/2) ++ (sinePair 3 2 (-s/2) ++ sinePair 5 2 (1/2))
  else sinePair 1 0 (s/2) ++ sinePair 3 2 (s/2)

private theorem row_coeff (three b : Bool) (k : Wave) :
    coeff (rows three b) k = coeff (Collision.output three b) k := by
  have app (a b : Poly) : coeff (a++b) k = (coeff a k).plus (coeff b k) := coeff_add _ _ _
  cases three <;> simp only [rows,Collision.output,Bool.false_eq_true, ↓reduceIte,
    app,Sparse.at_merge,Collision.sinWave,Sparse.at_sparse,sinePair]

private theorem synth_plus (u v : Poly) (j : Fin 3) (x y z : ℝ) :
    synth (u++v) j x y z = synth u j x y z + synth v j x y z := by simp [synth]

private theorem pair_analytic (k : Wave) (v : Vec) (j : Fin 3) (x y z : ℝ) :
    synth (Collision.pair k v) j x y z =
      ((2*((component j v).re*cos (angle k x y z) -
           (component j v).im*sin (angle k x y z)) : ℝ) : ℂ) := by
  have conjComponent : component j v.conj = (component j v).conj := by
    unfold component
    split <;> first | rfl | split <;> rfl
  have negAngle : angle k.neg x y z = - angle k x y z := by
    simp [angle,Wave.neg]
    ring
  simp only [synth,Collision.pair,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,conjComponent,Complex.exp_ofReal_mul_I,negAngle]
  apply Complex.ext <;> simp [Gaussian.conj,Complex.mul_re,Complex.mul_im,
    Complex.cos_ofReal_re,Complex.sin_ofReal_re] <;> ring

private theorem sine_pair (a b : ℤ) (c : ℚ) (j : Fin 3) (x y z : ℝ) :
    synth (sinePair a b c) j x y z =
    if j=2 then (((c:ℝ)*Real.sin ((a:ℝ)*x+(b:ℝ)*y) : ℝ) : ℂ) else 0 := by
  rw [sinePair,pair_analytic]
  fin_cases j <;> norm_num [component,angle,Gaussian.zero,Fin.ext_iff]
  ring

def vertical (three b : Bool) (x y : ℝ) :=
  let s : ℝ := Collision.sign b
  if three then -cosine 2 1 x y*(direction 1 (-2) (cosine 3 1) x y +
    s*direction 1 (-2) (cosine 1 1) x y)
  else -(s*cosine 1 1 x y)*direction 1 (-1) (cosine 2 1) x y

private theorem rows_synthesis (three b : Bool) (j : Fin 3) (x y z : ℝ) :
    synth (rows three b) j x y z = (if j=2 then (vertical three b x y : ℂ) else 0) := by
  have two : vertical false b x y = ((Collision.sign b:ℝ)/2)*(sin (3*x+2*y)+sin x) :=
    two_physical _ _ _
  have three' : vertical true b x y =
      (sin (5*x+2*y)-(Collision.sign b:ℝ)*sin (3*x+2*y)+(1+(Collision.sign b:ℝ))*sin x)/2 :=
    three_physical _ _ _
  cases three <;> by_cases h : j=2 <;>
    simp [rows,synth_plus,sine_pair,h,two,three'] <;> ring

/-- Normalized integration of the viscous field plus the physical directional derivative,
at all signed keys and in all components; the pressure contribution is zero here. -/
theorem physical_coefficient (ν : ℚ) (three b : Bool) (j : Fin 3) (k : Wave) :
    fourierCoeff (fun x y z => synth (laplacian ν (Collision.input three b)) j x y z +
      (if j=2 then (vertical three b x y : ℂ) else 0)) k =
      embed (component j (coeff (rhs ν (Collision.input three b)) k)) := by
  let a := laplacian ν (Collision.input three b)
  calc _ = fourierCoeff (fun x y z => synth (a++rows three b) j x y z) k := by
         congr 1
         funext x y z
         rw [synth_plus,rows_synthesis]
       _ = _ := by
         rw [fourierCoeff_synth, Collision.full_rhs, Sparse.at_merge,
           show coeff (a++rows three b) k = (coeff a k).plus (coeff (rows three b) k) from coeff_add _ _ _,
           row_coeff]

/-- A right derivative in the normalized L² space suffices; only the norm and scalar
multiplication are used here. Coefficients a sin(x)e₃ have squared norm a²/2. -/
theorem energy_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ℝ → E) (z : E) (a : ℝ)
    (slope : Tendsto (fun t : ℝ => t⁻¹ • v t) (𝓝[>] 0) (𝓝 z))
    (size : ‖z‖^2 = a^2/2) :
    Tendsto (fun t : ℝ => (‖v t‖^2/2)/t^2) (𝓝[>] 0) (𝓝 (a^2/4)) := by
  have h := (slope.norm.pow 2).div_const 2
  convert h using 1
  · funext t
    simp [norm_smul, Real.norm_eq_abs, mul_pow, div_eq_mul_inv]
    ring
  · rw [size]
    norm_num
    ring

end
end Toromi.CollisionBridge
