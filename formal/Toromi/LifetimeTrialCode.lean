import Toromi.LifetimeTableRat
import Mathlib.Data.List.ToFinsupp
import Mathlib.Data.Rat.Encodable

namespace Toromi.Lifetime.Approximation
open Sobolev Polynomial

/-- Low-power-first coefficients for the real and imaginary parts, in x, y, z order. -/
abbrev TrialChannels :=
  (List ℚ × List ℚ) × (List ℚ × List ℚ) × (List ℚ × List ℚ)

/-- Signed raw Fourier rows. Lookup uses the first row at a repeated key. -/
abbrev TrialCode := List (Lattice × TrialChannels)

namespace TrialCode

def polynomial (l : List ℚ) : Polynomial ℚ := ⟨.ofCoeff l.toFinsupp⟩

def channel (v : TrialChannels) (j : Fin 3) (im : Bool) : List ℚ :=
  let pair := if j = 0 then v.1 else if j = 1 then v.2.1 else v.2.2
  if im then pair.2 else pair.1

/-- Decode the finite syntax before the native table applies the Fourier constraints. -/
def decode (C : TrialCode) : Table where
  support := (C.map Prod.fst).toFinset
  rows k j b := polynomial (channel ((C.lookup k.val).getD default) j b)

/-- Repaired signed coefficient at a rational physical time. -/
def readRat (C : TrialCode) (t : ℚ) (k : Lattice) : Vec := C.decode.readRat t k

theorem readRat_spec (C : TrialCode) (t : ℚ) (k : Lattice) :
    EndpointConversion.packed (C.readRat t k) = C.decode.read (t : ℝ) k :=
  C.decode.read_rat t k

private def coefficients (p : Polynomial ℚ) : List ℚ :=
  List.ofFn (fun i : Fin (p.natDegree+1) => p.coeff i)

private theorem polynomial_coefficients (p : Polynomial ℚ) : polynomial (coefficients p) = p := by
  ext n
  change (coefficients p).toFinsupp n = p.coeff n
  by_cases h : n < p.natDegree+1
  · rw [List.toFinsupp_apply_lt _ n (by simpa [coefficients] using h)]
    simp only [coefficients,List.getElem_ofFn]
  · rw [List.toFinsupp_apply_le _ n (by simpa [coefficients] using le_of_not_gt h),
      coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n)]

private def channels (f : Fin 3 → Bool → Polynomial ℚ) : TrialChannels :=
  ((coefficients (f 0 false),coefficients (f 0 true)),
   (coefficients (f 1 false),coefficients (f 1 true)),
   (coefficients (f 2 false),coefficients (f 2 true)))

private theorem channel_channels (f : Fin 3 → Bool → Polynomial ℚ) (j : Fin 3) (b : Bool) :
    polynomial (channel (channels f) j b) = f j b := by
  fin_cases j <;> cases b <;> simp [channels,channel,polynomial_coefficients]

private theorem lookup_rows (keys : List Lattice) (f : Lattice → TrialChannels) (k : Lattice)
    (hk : k ∈ keys) : (keys.map (fun x => (x,f x))).lookup k = some (f k) := by
  induction keys with
  | nil => simp at hk
  | cons a tail ih =>
    by_cases e : k = a
    · subst k; simp
    · have mem : k ∈ tail := (List.mem_cons.mp hk).resolve_left e
      simp [List.lookup_cons,beq_eq_false_iff_ne.mpr e,ih mem]

private theorem table_eq {P Q : Table} (s : P.support = Q.support)
    (r : ∀ k (hp : k ∈ P.support) (hq : k ∈ Q.support) j b,
      P.rows ⟨k,hp⟩ j b = Q.rows ⟨k,hq⟩ j b) : P = Q := by
  cases P with
  | mk S f =>
    cases Q with
    | mk T g =>
      cases s
      congr
      funext k j b
      exact r k.val k.property k.property j b

/-- Every native finite polynomial table has a code with exactly its support and rows. -/
theorem decode_surjective : Function.Surjective decode := by
  intro P
  let f (k : Lattice) : TrialChannels := if h : k ∈ P.support then channels (P.rows ⟨k,h⟩) else default
  let C : TrialCode := P.support.toList.map (fun k => (k,f k))
  have s : C.decode.support = P.support := by simp [C,decode,List.map_map,Function.comp_def]
  refine ⟨C,table_eq s ?_⟩
  intro k _ hk j b
  have m := lookup_rows P.support.toList f k (Finset.mem_toList.mpr hk)
  change polynomial (channel ((C.lookup k).getD default) j b) = _
  rw [show C.lookup k = some (f k) from m]
  simpa only [Option.getD_some,f,dif_pos hk] using channel_channels (P.rows ⟨k,hk⟩) j b

end TrialCode
end Toromi.Lifetime.Approximation
