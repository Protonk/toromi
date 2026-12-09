import Toromi.ThreeShear

namespace Toromi.Collision
open Sparse ThreeShear

def pair (k : Wave) (v : Vec) : Poly := [⟨k.neg,v.conj⟩, ⟨k,v⟩]
def cosWave (x y : ℤ) (a b c : ℚ) := pair ⟨x,y,0⟩ (realVec (a/2) (b/2) (c/2))
def sinWave (x y : ℤ) (a : ℚ) := sparse (pair ⟨x,y,0⟩ ⟨.zero,.zero,⟨0,-a/2⟩⟩)
def sign (b : Bool) : ℚ := if b then 1 else -1

def input (three positive : Bool) :=
  let s := sign positive
  if three then merge (cosWave 2 1 1 (-2) 0) (merge (cosWave 3 1 0 0 1) (cosWave 1 1 0 0 s))
  else merge (cosWave 1 1 s (-s) 0) (cosWave 2 1 0 0 1)

def amplitude (three positive : Bool) : ℚ :=
  if three then (1 + sign positive)/2 else sign positive/2

def output (three positive : Bool) :=
  let s := sign positive
  if three then merge (sinWave 1 0 ((1+s)/2)) (merge (sinWave 3 2 (-s/2)) (sinWave 5 2 (1/2)))
  else merge (sinWave 1 0 (s/2)) (sinWave 3 2 (s/2))

def low := galerkin (fun k => decide (k.sq ≤ 1))
def record (u : Poly) := (low u, fun k => (coeff u k).absSq)

theorem pressure_and_output (three b : Bool) :
    raw (input three b) (input three b) = output three b ∧
    B (input three b) (input three b) = output three b := by
  cases three <;> cases b <;> decide +kernel

theorem full_rhs (ν : ℚ) (three b : Bool) (k : Wave) :
    coeff (rhs ν (input three b)) k =
    coeff (merge (laplacian ν (input three b)) (output three b)) k := by
  rw [← first_coeff, first, (pressure_and_output three b).2]

theorem admissible (three b : Bool) :
    isReal (input three b) = true ∧ isSolenoidal (input three b) = true ∧
    meanZero (input three b) = true ∧ low (input three b) = [] := by
  cases three <;> cases b <;> decide +kernel

private theorem checked_spectrum (three : Bool) :
    (((input three false).map Mode.k ++ (input three true).map Mode.k).all
      fun k => decide ((coeff (input three false) k).absSq = (coeff (input three true) k).absSq)) = true := by
  cases three <;> decide +kernel

theorem records_equal (three : Bool) : record (input three false) = record (input three true) := by
  apply Prod.ext
  · exact (admissible three false).2.2.2.trans (admissible three true).2.2.2.symm
  · funext k
    change (coeff _ k).absSq = (coeff _ k).absSq
    by_cases h : k ∈ (input three false).map Mode.k ++ (input three true).map Mode.k
    · exact of_decide_eq_true ((List.all_eq_true.mp (checked_spectrum three)) k h)
    · simp only [List.mem_append, not_or] at h
      rw [coeff_outside _ _ h.1, coeff_outside _ _ h.2]

theorem low_lap (ν : ℚ) (three b : Bool) : low (laplacian ν (input three b)) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro m hm
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hm
  exact List.filter_eq_nil_iff.mp (admissible three b).2.2.2 n hn

theorem low_nonlinear (three b : Bool) :
    low (B (input three b) (input three b)) = sinWave 1 0 (amplitude three b) := by
  cases three <;> cases b <;> decide +kernel

private theorem coeff_cut (keep : Wave → Bool) (u : Poly) (k : Wave) :
    coeff (galerkin keep u) k = if keep k then coeff u k else .zero := by
  induction u with
  | nil => cases keep k <;> rfl
  | cons m ms ih =>
    change coeff ((m::ms).filter (fun n => keep n.k)) k = _
    by_cases same : m.k = k
    · cases h : keep k <;> simp [same,h,Sparse.at_cons,galerkin] at ih ⊢ <;> rw [ih]
    · cases h : keep m.k <;> simp [h,same,Sparse.at_cons,galerkin] at ih ⊢ <;> exact ih

theorem low_rhs (ν : ℚ) (three b : Bool) (k : Wave) :
    coeff (low (rhs ν (input three b))) k = coeff (sinWave 1 0 (amplitude three b)) k := by
  rw [← low_nonlinear]
  simp only [low,coeff_cut]
  split
  · rename_i below
    have h := congrArg (fun a => coeff a k) (low_lap ν three b)
    simp only [low,coeff_cut,below,↓reduceIte] at h
    rw [← first_coeff,first,Sparse.at_merge,h]
    exact zero_plus _
  · rfl

def hsq (s : ℕ) (u : Poly) := ((keys u).map fun k => k.sq^s * (coeff u k).absSq).sum

theorem collision_size (b : Bool) : hsq 3 (input true b) = 1633/2 := by
  cases b <;> decide +kernel

theorem no_decoder (three : Bool) :
    ¬ ∃ f : (Poly × (Wave → ℚ)) → ℚ, ∀ b, f (record (input three b)) = amplitude three b := by
  rintro ⟨f,h⟩
  have he := congrArg f (records_equal three)
  rw [h,h] at he
  cases three <;> revert he <;> decide +kernel

/-- F_n(y)=(cos(ny),0,sin(ny)). -/
def harmonic (n : ℤ) (a : ℚ) := pair ⟨0,n,0⟩ ⟨⟨a/2,0⟩,.zero,⟨0,-a/2⟩⟩
def newCenter := harmonic 1 1
def removed := harmonic 2 (1/8)
def oldCenter := merge newCenter removed

theorem center_data :
    B oldCenter oldCenter = [] ∧ B newCenter newCenter = [] ∧
    hsq 3 oldCenter = 2 ∧ hsq 4 oldCenter = 5 ∧ hsq 3 (rhs 1 oldCenter) = 17 ∧
    hsq 3 newCenter = 1 ∧ hsq 4 newCenter = 1 ∧ hsq 3 (rhs 1 newCenter) = 1 ∧
    hsq 3 removed = 1 := by decide +kernel

/-- The nonlinear enstrophy production and the two product-rule terms in its derivative.
All three pairings use conjugation through energyRate. -/
theorem stretching_witness :
    let u := ThreeShear.input 1
    let b := B u u
    let j := first 1 u
    energyRate (laplacian (-1) u) b = 0 ∧
    energyRate (laplacian (-1) j) b = 3/2 ∧
    energyRate (laplacian (-1) u) (merge (B j u) (B u j)) = -3/4 := by
  decide +kernel

end Toromi.Collision
