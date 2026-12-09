import Toromi.Collision

namespace Toromi.ProducedMode
open Sparse ThreeShear

def tau : ℚ := 1 / 32768
def epsilon : ℚ := (1264 / 3) * tau^3
def radius : ℚ := 32^3 * epsilon + 16 * 33^3 / 2^33
def produced : Wave := target 2

/-- The center at the physical time τ, computed from the complete original jets. -/
def reference : Poly :=
  let a := ThreeShear.input 2
  let d := first 1 a
  polynomial a d (scale (1/2) (second 1 a d)) tau

def inPair (k : Wave) : Bool := decide (k = produced ∨ k = produced.neg)
def pairPart (u : Poly) := galerkin inPair u
def remainder (u : Poly) := galerkin (fun k => !inPair k) u
def flip (u : Poly) : Poly :=
  u.map fun m => ⟨m.k, if inPair m.k then m.v.scale (-1) else m.v⟩

/-- The observation is evaluated at any signed frequency, even if an input has duplicate rows. -/
theorem flip_coeff (u : Poly) (k : Wave) :
    coeff (flip u) k = if inPair k then (coeff u k).scale (-1) else coeff u k := by
  induction u with
  | nil =>
    cases inPair k
    · rfl
    · change Vec.zero = Vec.zero.scale (-1)
      decide +kernel
  | cons m ms ih =>
    change coeff (⟨m.k, _⟩ :: flip ms) k = _
    rw [at_cons, at_cons, ih]
    by_cases hk : m.k = k
    · simp only [hk, ↓reduceIte]
      cases inPair k
      · rfl
      · change (m.v.scale (-1)).plus ((coeff ms k).scale (-1)) = (m.v.plus (coeff ms k)).scale (-1)
        ext <;> simp [Vec.plus, Vec.scale, Gaussian.plus, Gaussian.scale, add_comm]
    · simp [hk]

theorem flip_energy (u : Poly) (k : Wave) : energyAt (flip u) k = energyAt u k := by
  unfold energyAt
  rw [flip_coeff]
  cases inPair k <;> simp [Vec.absSq, Gaussian.absSq, Vec.scale, Gaussian.scale]

def constantResidual (v : Poly) := scale (-1) (first 1 v)

theorem residual_coeff (v : Poly) (k : Wave) :
    coeff (constantResidual v) k = (coeff (rhs 1 v) k).scale (-1) := by
  rw [constantResidual, at_scale, first_coeff]

def outputKey : Wave := ⟨1,2,2⟩
def read (v : Vec) : ℚ := v.y.im - v.z.im

/-- Sum all ordered pairs at ℓ before applying its pressure projection. -/
def readB (a b : Poly) := read (leray outputKey (coeff (convolution advect a b) outputKey))

theorem readB_spec (a b : Poly) :
    readB a b = read (coeff (B a b) outputKey) := congrArg read (at_B a b outputKey).symm

def orderedReadings (v : Poly) : List ℚ :=
  let g := pairPart v
  let h := remainder v
  [readB g h, readB h g, readB g g, readB h h, readB v v]

def majorant (s : ℕ) (v : Poly) := bound (fun k => (length₁ k : ℚ)^s) v

/-- Both norms charge the full difference from the received center. -/
def paid (s : ℕ) (center : Poly) (opening proposed : ℚ) : Bool :=
  decide (opening ≤ proposed ∧
    Collision.hsq s (merge center (scale (-1) reference)) ≤ (proposed - opening)^2)

def estimators (v r : Poly) : Prop :=
  Collision.hsq 0 v ≤ 3/2 ∧ gradSum v ≤ 5 ∧ residualSum r ≤ 10 ∧
  majorant 3 v ≤ 11 ∧ majorant 4 v ≤ 19 ∧ majorant 3 r ≤ 124

instance (v r : Poly) : Decidable (estimators v r) := by unfold estimators; infer_instance

/-- The checker compares all residual rows with the untruncated projected field. -/
def accepts (v r : Poly) (ordered : List ℚ) (l2 h3 : ℚ) : Bool :=
  paid 0 v epsilon l2 && paid 3 v radius h3 && isReal v && isSolenoidal v && meanZero v &&
  decide (l2 = epsilon ∧ h3 = radius) &&
  decide (v = reference ∧ orderedReadings v = ordered ∧ estimators v r ∧ constantResidual v = r)

theorem accepted_fields {v r : Poly} {ordered : List ℚ} {l2 h3 : ℚ}
    (h : accepts v r ordered l2 h3 = true) :
    v = reference ∧ orderedReadings v = ordered ∧ estimators v r ∧ constantResidual v = r :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).2

theorem accepted_budgets {v r : Poly} {ordered : List ℚ} {l2 h3 : ℚ}
    (h : accepts v r ordered l2 h3 = true) : l2 = epsilon ∧ h3 = radius :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem reference_estimators : estimators reference (constantResidual reference) := by decide +kernel

theorem reference_support_check : reference.length = 38 ∧
    reference.all (fun m => decide (length₁ m.k ≤ 5)) = true := by decide +kernel

theorem reference_support (k : Wave) (h : 5 < length₁ k) : coeff reference k = Vec.zero := by
  apply coeff_outside
  rintro hk
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hk
  exact (Nat.not_le_of_lt h) (of_decide_eq_true
    ((List.all_eq_true.mp reference_support_check.2) m hm))

theorem flip_legal : [reference,flip reference].all
    (fun a => isReal a && isSolenoidal a && meanZero a) = true := by decide +kernel

theorem flip_readings :
    coeff reference produced = realVec (-tau^2/8) (-tau^2/8) (tau^2/8) ∧
    coeff (flip reference) produced = realVec (tau^2/8) (tau^2/8) (-tau^2/8) := by
  decide +kernel

theorem flip_distance :
    Collision.hsq 3 (merge (flip reference) (scale (-1) reference)) = 81*tau^4 ∧
    Collision.hsq 0 (merge (flip reference) (scale (-1) reference)) = 3*tau^4/8 ∧
    0 < 9*tau^2 ∧ (9*tau^2)^2 = 81*tau^4 ∧ 9*tau^2 < radius ∧
    epsilon^2 < 3*tau^4/8 ∧ radius = 108443/1610612736 ∧ radius < 1/10000 := by
  decide +kernel

theorem background_coefficients :
    (coeff reference ⟨0,1,0⟩).absSq ≤ 1/4 ∧ coeff reference ⟨2,3,4⟩ = Vec.zero ∧
    (coeff reference produced).absSq ≤ tau^4 := by decide +kernel

theorem successor_readings :
    let g := pairPart reference
    let h := remainder reference
    let tagged := readB g h + readB h g + readB g g
    readB reference reference = tagged + readB h h ∧
    (3/16 - 1/1000)*tau^2 ≤ readB reference reference ∧
    (3/16 - 1/1000)*tau^2 ≤ tagged ∧ |readB h h| ≤ tau^3 ∧
    readB (flip reference) (flip reference) < 0 := by decide +kernel

theorem flip_rate_margin : readB (flip reference) (flip reference) ≤
    -((3/16 - 1/1000)*tau^2) := by decide +kernel

/-- Scalar use of the absolute errors for the full and tagged receivers. -/
theorem post_margin (total tagged : ℚ)
    (ht : (3/16 - 1/1000)*tau^2 - (45/4)*tau^2/75 ≤ total)
    (hg : (3/16 - 1/1000)*tau^2 - 5*tau^2/75 ≤ tagged) :
    tau^2/32 ≤ total ∧ tau^2/10 ≤ tagged := by
  exact ⟨le_trans (by decide +kernel) ht, le_trans (by decide +kernel) hg⟩

end Toromi.ProducedMode
