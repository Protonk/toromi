import Mathlib.Data.Rat.Defs
import Mathlib.Data.List.Dedup

namespace Toromi

@[ext] structure Wave where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq, Repr

@[ext] structure Gaussian where
  re : ℚ
  im : ℚ
  deriving DecidableEq, Repr

@[ext] structure Vec where
  x : Gaussian
  y : Gaussian
  z : Gaussian
  deriving DecidableEq, Repr

structure Mode where
  k : Wave
  v : Vec
  deriving DecidableEq, Repr

abbrev Poly := List Mode

def Wave.plus (p q : Wave) : Wave := ⟨p.x + q.x, p.y + q.y, p.z + q.z⟩
def Wave.neg (k : Wave) : Wave := ⟨-k.x, -k.y, -k.z⟩
def Wave.origin : Wave := ⟨0, 0, 0⟩
def Wave.sq (k : Wave) : ℚ := (k.x : ℚ)^2 + (k.y : ℚ)^2 + (k.z : ℚ)^2

def Gaussian.zero : Gaussian := ⟨0, 0⟩
def Gaussian.plus (a b : Gaussian) : Gaussian := ⟨a.re + b.re, a.im + b.im⟩
def Gaussian.times (a b : Gaussian) : Gaussian :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def Gaussian.scale (t : ℚ) (a : Gaussian) : Gaussian := ⟨t * a.re, t * a.im⟩
def Gaussian.conj (a : Gaussian) : Gaussian := ⟨a.re, -a.im⟩
def Gaussian.absSq (a : Gaussian) : ℚ := a.re^2 + a.im^2

def Vec.zero : Vec := ⟨.zero, .zero, .zero⟩
def Vec.plus (a b : Vec) : Vec := ⟨a.x.plus b.x, a.y.plus b.y, a.z.plus b.z⟩
def Vec.scale (t : ℚ) (v : Vec) : Vec := ⟨v.x.scale t, v.y.scale t, v.z.scale t⟩
def Vec.mul (c : Gaussian) (v : Vec) : Vec := ⟨c.times v.x, c.times v.y, c.times v.z⟩
def Vec.conj (v : Vec) : Vec := ⟨v.x.conj, v.y.conj, v.z.conj⟩
def Vec.absSq (v : Vec) : ℚ := v.x.absSq + v.y.absSq + v.z.absSq
def dotK (k : Wave) (v : Vec) : Gaussian :=
  ((v.x.scale k.x).plus (v.y.scale k.y)).plus (v.z.scale k.z)
def dot (u v : Vec) : Gaussian := ((u.x.times v.x).plus (u.y.times v.y)).plus (u.z.times v.z)
def longitudinal (k : Wave) (c : Gaussian) : Vec := ⟨c.scale k.x, c.scale k.y, c.scale k.z⟩
def leray (k : Wave) (v : Vec) : Vec :=
  if k = .origin then v else v.plus (longitudinal k ((dotK k v).scale (-1 / k.sq)))

def coeff (u : Poly) (k : Wave) : Vec :=
  u.foldr (fun m acc => if m.k = k then m.v.plus acc else acc) .zero
theorem coeff_outside (u : Poly) (k : Wave) (h : k ∉ u.map Mode.k) : coeff u k = .zero := by
  induction u with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    change (if m.k = k then _ else coeff ms k) = _
    rw [if_neg (Ne.symm h.1), ih h.2]

def add (u v : Poly) : Poly := u ++ v
def diff (j : Fin 3) (u : Poly) : Poly :=
  u.map fun m => ⟨m.k, m.v.mul ⟨0, (if j = 0 then m.k.x else if j = 1 then m.k.y else m.k.z : ℤ)⟩⟩
def laplacian (ν : ℚ) (u : Poly) : Poly := u.map fun m => ⟨m.k, m.v.scale (-ν * m.k.sq)⟩

/-- Every ordered pair contributes at its sum. Supply a bilinear coefficient law. -/
def convolution (f : Mode → Mode → Vec) (u v : Poly) : Poly :=
  u.flatMap fun p => v.map fun q => ⟨p.k.plus q.k, f p q⟩
def advect (p q : Mode) : Vec := q.v.mul ((⟨0, -1⟩ : Gaussian).times (dotK q.k p.v))
def project (u : Poly) : Poly := u.map fun m => ⟨m.k, leray m.k m.v⟩
def nonlinear (u : Poly) : Poly := project (convolution advect u u)

/-- Visit both partners next to the first occurrence. Drop only exact zeros. -/
def keys (u : Poly) : List Wave := (u.flatMap fun m => [m.k, m.k.neg]).reverse.dedup.reverse
def compact (u : Poly) : Poly := ((keys u).map fun k => (⟨k, coeff u k⟩ : Mode)).filter (·.v != Vec.zero)
def rhsRaw (ν : ℚ) (u : Poly) : Poly := add (laplacian ν u) (nonlinear u)
def rhs (ν : ℚ) (u : Poly) : Poly := compact (rhsRaw ν u)
def galerkin (keep : Wave → Bool) (u : Poly) : Poly := u.filter fun m => keep m.k

def isReal (u : Poly) : Bool := (keys u).all fun k => decide (coeff u k.neg = (coeff u k).conj)
def isSolenoidal (u : Poly) : Bool :=
  (keys u).all fun k => decide (dotK k (coeff u k) = .zero)
def meanZero (u : Poly) : Bool := decide (coeff u .origin = .zero)
def energyAt (u : Poly) (k : Wave) : ℚ := (coeff u k).absSq / 2
def spectrum (u : Poly) := (compact u).map fun m => (m.k, m.v.absSq / 2)
def energy (u : Poly) : ℚ := ((keys u).map (energyAt u)).sum
def dissipation (u : Poly) : ℚ := ((keys u).map fun k => k.sq * (coeff u k).absSq).sum
def energyRate (u a : Poly) : ℚ := ((keys u).map fun k => (dot (coeff u k).conj (coeff a k)).re).sum

end Toromi
