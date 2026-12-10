import Toromi.NextDataJet
import Mathlib.Data.List.Chain
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Toromi.NextData
open Sparse CubicData

private theorem lookup_unique (p : Poly) (h : (p.map Mode.k).Nodup) (r : Mode) (hr : r ∈ p) :
    coeff p r.k = r.v := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hr with hr | hr
    · subst r
      simp [at_cons,coeff_outside p _ hn,plus_zero]
    · have ne : a.k ≠ r.k := fun eq => hn (eq ▸ List.mem_map_of_mem hr)
      simp [at_cons,ne,ih ht hr]

theorem hsq_rows (p : Poly) (hp : (p.map Mode.k).Nodup) :
    Collision.hsq 0 p = rowSquare p := by
  classical
  let f (k : Wave) := (coeff p k).absSq
  have sub : (p.map Mode.k).toFinset ⊆ (keys p).toFinset := by
    intro k hk
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    simp only [List.mem_toFinset, keys,List.mem_reverse,List.mem_dedup,List.mem_flatMap]
    exact ⟨r,hr,.head _⟩
  have zero (k : Wave) (_ : k ∈ (keys p).toFinset) (hk : k ∉ (p.map Mode.k).toFinset) : f k = 0 := by
    rw [List.mem_toFinset] at hk
    simp [f,coeff_outside p k hk,Vec.zero,Vec.absSq,Gaussian.zero,Gaussian.absSq]
  have nd : (keys p).Nodup := List.nodup_reverse.mpr (List.nodup_dedup _)
  simp only [Collision.hsq,pow_zero,one_mul]
  change ((keys p).map f).sum = _
  rw [← List.sum_toFinset _ nd,← Finset.sum_subset sub zero,List.sum_toFinset _ hp,List.map_map]
  unfold rowSquare
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  change (coeff p r.k).absSq = _
  rw [lookup_unique p hp r hr]

private def orderKey (k : Wave) : ℤ := 1000000*k.x+1000*k.y+k.z

private theorem distinct (p : Poly) (h : ((p.map Mode.k).map orderKey).IsChain (· < ·)) :
    (p.map Mode.k).Nodup := List.Nodup.of_map orderKey (List.isChain_iff_pairwise.mp h).nodup

set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

theorem residual_hsq :
    Collision.hsq 0 (residual 3) ≤ 105^2 ∧ Collision.hsq 0 (residual 4) ≤ 64^2 ∧
    Collision.hsq 0 (residual 5) ≤ 95^2 ∧ Collision.hsq 0 (residual 6) ≤ 100^2 := by
  rw [hsq_rows, hsq_rows, hsq_rows, hsq_rows]
  · exact residual_squares
  all_goals apply distinct
  all_goals first | rw [rows3_eq] | rw [rows4_eq] | rw [rows5_eq] | rw [rows6_eq]
  all_goals decide +kernel

end Toromi.NextData
