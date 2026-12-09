import Toromi.Fourier

namespace Toromi.PhasePair

def ex : Wave := ⟨1, 0, 0⟩
def ey : Wave := ⟨0, 1, 0⟩
def sumKey : Wave := ⟨1, 1, 0⟩
def diffKey : Wave := ⟨1, -1, 0⟩
def newKey : Wave := ⟨2, 1, 0⟩
def sign (positive : Bool) : ℚ := if positive then 1 else -1
def pair (k : Wave) (v : Vec) : Poly := [⟨k, v⟩, ⟨k.neg, v.conj⟩]
def cosY (c : ℚ) : Vec := ⟨.zero, ⟨c/2, 0⟩, .zero⟩
def cosZ (c : ℚ) : Vec := ⟨.zero, .zero, ⟨c/2, 0⟩⟩
def sinZ (s : ℚ) : Vec := ⟨.zero, .zero, ⟨0, -s/2⟩⟩

def input (positive : Bool) : Poly :=
  pair ex (cosY 8) ++ pair ey (sinZ (sign positive)) ++ pair sumKey (cosZ 1)

/-- Independent product-to-sum calculation of the full output. -/
def acceleration (positive : Bool) : Poly :=
  let σ := sign positive
  pair ex (cosY (-8)) ++ pair ey (sinZ (4-σ)) ++ pair sumKey (cosZ (-2-4*σ)) ++
    pair diffKey (cosZ (-4*σ)) ++ pair newKey (sinZ 4)

set_option maxRecDepth 8192 in
theorem rhs_eq (positive : Bool) : rhs 1 (input positive) = acceleration positive := by
  cases positive <;> decide +kernel

def spectrum (u : Poly) := (compact u).map fun m => (m.k, m.v.absSq / 2)
def cosine (u : Poly) : ℚ := 2 * (coeff u sumKey).z.re
def newSine (u : Poly) : ℚ := -2 * (coeff u newKey).z.im
def selectedRate (u a : Poly) : ℚ := cosine u * cosine a / 2

theorem spectrum_eq : spectrum (input false) = spectrum (input true) := by decide +kernel

theorem energyAt_eq (k : Wave) : energyAt (input false) k = energyAt (input true) k := by
  by_cases h : k ∈ (input false).map Mode.k
  · change k ∈ [ex, ex.neg, ey, ey.neg, sumKey, sumKey.neg] at h
    simp only [List.mem_cons, List.not_mem_nil] at h
    rcases h with h|h|h|h|h|h|h <;> first | contradiction | subst k; decide +kernel
  · have hh : (input false).map Mode.k = (input true).map Mode.k := rfl
    simp [energyAt, coeff_outside _ _ h, coeff_outside _ _ (hh ▸ h)]

theorem initial (b : Bool) :
    isReal (input b) = true ∧ isSolenoidal (input b) = true ∧ meanZero (input b) = true ∧
    energy (input b) = 33/2 ∧ dissipation (input b) = 67/2 ∧ cosine (input b) = 1 ∧
    newSine (input b) = 0 := by cases b <;> decide +kernel

theorem rates (b : Bool) :
    cosine (rhs 1 (input b)) = (if b then -6 else 2) ∧
    selectedRate (input b) (rhs 1 (input b)) = (if b then -3 else 1) ∧
    newSine (rhs 1 (input b)) = 4 ∧ energyRate (input b) (rhs 1 (input b)) = -67/2 := by
  rw [rhs_eq]
  cases b <;> decide +kernel

theorem no_spectrum_decoder :
    ¬ ∃ read : List (Wave × ℚ) → ℚ, ∀ b, read (spectrum (input b)) =
        selectedRate (input b) (rhs 1 (input b)) := by
  rintro ⟨read, h⟩
  have a := (h false).trans (rates false).2.1
  have b := (h true).trans (rates true).2.1
  rw [spectrum_eq] at a
  exact (by decide : (1 : ℚ) ≠ -3) (a.symm.trans b)

theorem sign_bit (b : Bool) : (if b then -3 else 1) = selectedRate (input b) (rhs 1 (input b)) :=
  (rates b).2.1.symm

theorem split_rate (b : Bool) :
    selectedRate (input b) (laplacian 1 (input b)) = -1 ∧
    selectedRate (input b) (nonlinear (input b)) = (if b then -2 else 2) := by
  cases b <;> decide +kernel

theorem no_pointwise_decoder :
    ¬ ∃ read : (Wave → ℚ) → ℚ, ∀ b, read (energyAt (input b)) =
      selectedRate (input b) (rhs 1 (input b)) := by
  rintro ⟨read, h⟩
  have eq := congrArg read (funext energyAt_eq)
  rw [h, h, (rates false).2.1, (rates true).2.1] at eq
  exact (by decide : (1 : ℚ) ≠ -3) eq

end Toromi.PhasePair
