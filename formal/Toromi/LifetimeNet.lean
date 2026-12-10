import Toromi.LifetimeMesh
import Toromi.LifetimeTableState
import Toromi.LifetimeCompact

namespace Toromi.Lifetime.Mesh
open Sobolev PeriodicStability SuccessorProcedure GlobalControl Approximation Finset Real
noncomputable section

abbrev Code (R N M : ℕ) :=
  (k : ↥(cube N)) → Fin 3 → Bool → ↥(Finset.Icc (-(R*M:ℤ)) (R*M))

def table {R N M : ℕ} (c : Code R N M) : Table where
  support := cube N
  rows k j b := Polynomial.C ((c k j b : ℤ)/ (M:ℚ))

private theorem neg_mem (k : Lattice) (n : ℕ) : -k ∈ cube n ↔ k ∈ cube n := by
  simp [mem_cube,radius]

private theorem row_bound (a : State) {R : ℕ} (ar : sizeAt 5 a.val ≤ R) (k : Lattice) :
    ‖a.val k‖ ≤ R := by
  by_cases hz : k=0
  · simp [hz,a.property.1.1]
  have h := ((mem_dataBall a (Nat.cast_nonneg R)).mpr ar).2 {k}
  simp only [sum_singleton] at h
  have b : ‖a.val k‖ ≤ profile 5 a.val k := le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (frequency_gap hz))
  nlinarith only [h,b,norm_nonneg (a.val k),Nat.cast_nonneg (α := ℝ) R]

/-- Select mesh coordinates for an unknown state. Only the enumeration of all
codes is needed to build the net; selecting this particular code is analytical. -/
def encode (a : State) {R N M : ℕ} (ar : sizeAt 5 a.val ≤ R) (hm : 0 < M) : Code R N M :=
  fun k j b =>
    let z := a.val k j
    let v := if b then z.im else z.re
    ⟨digit M v,digit_bound hm (by
      have bound := (PiLp.norm_apply_le (a.val k) j).trans (row_bound a ar k)
      cases b
      · exact (Complex.abs_re_le_norm _).trans bound
      · exact (Complex.abs_im_le_norm _).trans bound)⟩

private theorem raw_mesh (a : State) {R N M : ℕ} (ar : sizeAt 5 a.val ≤ R) (hm : 0 < M) (k : Lattice) :
    (table (encode (N := N) a ar hm)).raw 0 k = if k ∈ cube N then vectorValue M (a.val k) else 0 := by
  by_cases hk : k ∈ cube N
  · ext j
    apply Complex.ext <;> simp [Table.raw,table,encode,hk,realPoly,vectorValue,complexValue,value]
  · simp [Table.raw,table,hk]

private theorem repair_row (f : Coeffs) {k : Lattice} {d : ℝ} (hd : 0 ≤ d)
    (hf : ‖f k‖ ≤ d) (hn : ‖f (-k)‖ ≤ d) : ‖repair f k‖ ≤ d := by
  by_cases hz : k=0
  · simp [repair,hz,hd]
  rw [repair,if_neg hz,norm_smul]
  have h := norm_add_le (projector k (f k)) (conjugate (projector (-k) (f (-k))))
  rw [conjugate_norm] at h
  rw [show ‖(1/2:ℝ)‖=1/2 by norm_num]
  have a := (LocalH3.projection_norm k (f k)).trans hf
  have b := (LocalH3.projection_norm (-k) (f (-k))).trans hn
  change ‖projector k (f k)‖ ≤ d at a
  change ‖projector (-k) (f (-k))‖ ≤ d at b
  linarith

theorem net_cover {R N M : ℕ} (a : State) (ar : sizeAt 5 a.val ≤ R) (hn : 0 < N) (hm : 0 < M) :
    ∃ c : Code R N M, sizeAt 5 ((table c).read 0) ≤ R ∧
      minusOne (a.val-(table c).read 0) ≤ ((2*N+1)^3:ℕ)*(3/(M:ℝ)) + sqrt (tailSquare N)*(2*R) := by
  let c := encode (N := N) a ar hm
  let P := table c
  have raw (k : Lattice) := raw_mesh (N := N) a ar hm k
  have rn (k : Lattice) : ‖P.raw 0 k‖ ≤ ‖a.val k‖ := by
    rw [show P.raw 0 k = _ from raw k]
    split_ifs
    · exact (vector_spec hm _).1
    · simp
  have each (k : Lattice) : ‖P.read 0 k‖ ≤ ‖a.val k‖ := by
    apply repair_row _ (norm_nonneg _) (rn k)
    have e : ‖a.val (-k)‖ = ‖a.val k‖ := by rw [a.property.1.2.1]; exact conjugate_norm _
    exact (rn _).trans_eq e
  have rP : sizeAt 5 (P.read 0) ≤ R := by
    apply le_trans _ ar
    apply Real.sqrt_le_sqrt
    apply (P.regular 5 0).tsum_le_tsum _ a.property.2
    intro k
    exact pow_le_pow_left₀ (mul_nonneg (by positivity) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (each k) (pow_nonneg (norm_nonneg _) 5)) 2
  refine ⟨c,rP,?_⟩
  have cost := measured_distance a (P.state 0) hn
  have row (k : Lattice) (hk : k ∈ cube N) :
      negativeRow (a.val-P.read 0) k ≤ 3/(M:ℝ) := by
    have err (l : Lattice) (hl : l ∈ cube N) : ‖(P.raw 0-a.val) l‖ ≤ 3/(M:ℝ) := by
      change ‖P.raw 0 l-a.val l‖ ≤ _
      rw [show P.raw 0 l = _ from raw l,if_pos hl]
      exact (vector_spec hm _).2
    have b := repair_row _ (by positivity : 0 ≤ 3/(M:ℝ)) (err k hk) (err (-k) ((neg_mem _ _).mpr hk))
    rw [repair_sub,repair_fixes _ a.property.1] at b
    by_cases hz : k=0
    · subst k
      change (length 0)⁻¹ * ‖a.val 0-P.read 0 0‖ ≤ _
      rw [a.property.1.1,(P.legal 0).1,sub_zero,norm_zero,mul_zero]
      positivity
    change (length k)⁻¹ * ‖a.val k-P.read 0 k‖ ≤ _
    rw [norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (frequency_gap hz))).trans b
  have low := sum_le_sum row
  rw [sum_const,nsmul_eq_mul,card_cube] at low
  have total := mul_le_mul_of_nonneg_left (add_le_add ar rP) (sqrt_nonneg (tailSquare N))
  change minusOne (a.val-P.read 0) ≤ (∑ k ∈ cube N, negativeRow (a.val-P.read 0) k) +
    sqrt (tailSquare N)*(sizeAt 5 a.val+sizeAt 5 (P.read 0)) at cost
  linarith only [cost,low,total]

end
end Toromi.Lifetime.Mesh
