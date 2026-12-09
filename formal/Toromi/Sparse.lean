import Toromi.Admissible
namespace Toromi.Sparse

/-- Canonical inputs have increasing lexicographic keys. The coefficient identities
below hold even for unordered inputs and repeated keys. -/
def before (p q : Wave) : Bool :=
  if p.x = q.x then if p.y = q.y then decide (p.z < q.z) else decide (p.y < q.y)
  else decide (p.x < q.x)

def keep (m : Mode) (tail : Poly) : Poly := if m.v = .zero then tail else m :: tail

def mergeStep (m : Mode) (ms : Poly) (next : Poly → Poly) : Poly → Poly
  | [] => m :: ms
  | n :: ns =>
    if m.k = n.k then keep ⟨m.k, m.v.plus n.v⟩ (next ns)
    else if before m.k n.k then m :: next (n :: ns)
    else n :: mergeStep m ms next ns

def merge : Poly → Poly → Poly
  | [], b => b
  | m :: ms, b => mergeStep m ms (merge ms) b

def sparse (a : Poly) : Poly := a.foldr keep []
def scale (t : ℚ) (a : Poly) : Poly := a.map fun m => ⟨m.k, m.v.scale t⟩

/-- Translation by p preserves the order of the right operand. -/
def raw : Poly → Poly → Poly
  | [], _ => []
  | p :: ps, b => merge (sparse (b.map fun q => ⟨p.k.plus q.k, advect p q⟩)) (raw ps b)

def B (a b : Poly) := sparse (project (raw a b))

theorem at_cons (m : Mode) (s : Poly) (k : Wave) :
    coeff (m :: s) k = (if m.k = k then m.v.plus (coeff s k) else coeff s k) := rfl

theorem at_keep (m : Mode) (s : Poly) (k : Wave) : coeff (keep m s) k = coeff (m :: s) k := by
  simp only [keep]; split
  · rename_i h; simp [at_cons, h, zero_plus]
  · rfl

private theorem assoc (a b c : Vec) : (a.plus b).plus c = a.plus (b.plus c) := by
  ext <;> simp [Vec.plus, Gaussian.plus, add_assoc]
private theorem swap (a b c : Vec) : a.plus (b.plus c) = b.plus (a.plus c) := by
  ext <;> simp [Vec.plus, Gaussian.plus, add_left_comm]

theorem at_merge (a b : Poly) (k : Wave) : coeff (merge a b) k = (coeff a k).plus (coeff b k) := by
  induction a generalizing b with
  | nil => exact (zero_plus _).symm
  | cons m ms ih =>
    change coeff (mergeStep m ms (merge ms) b) k = _
    induction b with
    | nil => exact (plus_zero _).symm
    | cons n ns inner =>
      rw [mergeStep]
      split
      · rename_i h
        simp only [at_keep, at_cons, ih]
        by_cases hk : m.k = k <;> simp [hk, ← h, assoc, swap]
      · split
        · simp only [at_cons, ih]; split <;> simp [assoc]
        · simp only [at_cons, inner]
          by_cases hm : m.k = k <;> by_cases hn : n.k = k <;> simp [hm, hn, swap, assoc]

theorem at_sparse (a : Poly) (k : Wave) : coeff (sparse a) k = coeff a k := by
  induction a with
  | nil => rfl
  | cons m ms ih => change coeff (keep m (sparse ms)) k = _; simp only [at_keep, at_cons, ih]

theorem at_scale (t : ℚ) (a : Poly) (k : Wave) : coeff (scale t a) k = (coeff a k).scale t := by
  induction a with
  | nil => ext <;> simp [coeff, scale, Vec.zero, Vec.scale, Gaussian.zero, Gaussian.scale]
  | cons m ms ih =>
    change coeff (⟨m.k,m.v.scale t⟩ :: scale t ms) k = _
    simp only [at_cons, ih]; split
    · ext <;> simp [Vec.plus, Vec.scale, Gaussian.scale, Gaussian.plus, mul_add]
    · rfl

theorem at_raw (a b : Poly) (k : Wave) : coeff (raw a b) k = coeff (convolution advect a b) k := by
  induction a with
  | nil => rfl
  | cons p ps ih =>
    rw [raw, at_merge, at_sparse, ih]
    exact (coeff_add _ _ _).symm

theorem at_B (a b : Poly) (k : Wave) :
    coeff (B a b) k = leray k (coeff (convolution advect a b) k) := by
  rw [B, at_sparse, coeff_project, at_raw]

end Toromi.Sparse
