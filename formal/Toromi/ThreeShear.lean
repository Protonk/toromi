import Toromi.Sparse
namespace Toromi.ThreeShear
open Sparse

def realVec (x y z : ℚ) : Vec := ⟨⟨x,0⟩,⟨y,0⟩,⟨z,0⟩⟩
def input (m : ℤ) : Poly :=
  [⟨⟨-1,0,0⟩,realVec 0 (1/2) 0⟩, ⟨⟨0,-1,0⟩,realVec 0 0 (1/2)⟩,
   ⟨⟨0,0,-m⟩,realVec (1/2) 0 0⟩, ⟨⟨0,0,m⟩,realVec (1/2) 0 0⟩,
   ⟨⟨0,1,0⟩,realVec 0 0 (1/2)⟩, ⟨⟨1,0,0⟩,realVec 0 (1/2) 0⟩]
def target (m : ℤ) : Wave := ⟨1,1,m⟩
def first (ν : ℚ) (a : Poly) := merge (laplacian ν a) (B a a)
def second (ν : ℚ) (a d : Poly) := merge (laplacian ν d) (merge (B d a) (B a d))
def cosine (v : Vec) := realVec (2*v.x.re) (2*v.y.re) (2*v.z.re)

def polynomial (a d h : Poly) (t : ℚ) := merge a (merge (scale t d) (scale (t^2) h))

theorem polynomial_read (a d h : Poly) (k : Wave) (t : ℚ) :
    (coeff (polynomial a d h t) k).z.re =
      (coeff a k).z.re + t*(coeff d k).z.re + t^2*(coeff h k).z.re := by
  simp only [polynomial, at_merge, at_scale]
  simp [Vec.plus, Vec.scale, Gaussian.plus, Gaussian.scale, add_assoc]

/-- Coefficients of U' − ΔU − B(U,U), with U=a+td+t²h, in ascending time degree. -/
def residual (a d h : Poly) : Fin 5 → Poly
  | 0 => merge d (scale (-1) (first 1 a))
  | 1 => merge (scale 2 h) (scale (-1) (second 1 a d))
  | 2 => scale (-1) (merge (laplacian 1 h) (merge (B a h) (merge (B d d) (B h a))))
  | 3 => scale (-1) (merge (B d h) (B h d))
  | 4 => scale (-1) (B h h)

def mass (v : Vec) : ℚ :=
  |v.x.re| + |v.x.im| + |v.y.re| + |v.y.im| + |v.z.re| + |v.z.im|
def length₁ (k : Wave) := k.x.natAbs + k.y.natAbs + k.z.natAbs
def bound (weight : Wave → ℚ) (a : Poly) : ℚ := (a.map fun m => weight m.k * mass m.v).sum
def gradSum := bound (fun k => (length₁ k : ℚ))
def residualSum := bound (fun _ => 1)
def weightedSum := bound (fun k => 2 ^ length₁ k)

theorem first_coeff (ν : ℚ) (a : Poly) (k : Wave) :
    coeff (first ν a) k = coeff (rhs ν a) k := by
  rw [first, at_merge, at_B, rhs, coeff_compact, rhsRaw, coeff_add, nonlinear, coeff_project]

/-- Rational implication at every rational time. The real-time comparison is in ShearStability. -/
theorem receiver_budget (r τ t observed : ℚ) (hr : 0 ≤ r) (ht : 0 < t) (hτ : t ≤ τ)
    (hbudget : 32*r*τ ≤ 3) (hread : t^2/8 - (2*r/3)*t^3 ≤ observed) :
    0 < t^2/16 ∧ t^2/16 ≤ observed := by
  constructor
  · exact div_pos (pow_pos ht _) (by norm_num)
  · have h1 := mul_le_mul_of_nonneg_left hτ (by positivity : 0 ≤ 32*r)
    have h2 := mul_le_mul_of_nonneg_right (h1.trans hbudget) (sq_nonneg t)
    nlinarith

end Toromi.ThreeShear
