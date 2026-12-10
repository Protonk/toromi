import Toromi.LifetimeTable
import Toromi.SuccessorProcedure

namespace Toromi.Lifetime.Approximation
open Sobolev PeriodicStability SuccessorProcedure
noncomputable section

def Table.keys (P : Table) := P.support ∪ P.support.image Neg.neg

theorem Table.zero_off (P : Table) {k : Lattice} (hk : k ∉ P.keys) (t : ℝ) : P.read t k = 0 := by
  apply P.off (fun h => hk (Finset.mem_union_left _ h))
  intro h
  exact hk (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-k,h,neg_neg _⟩))

theorem Table.regular (P : Table) (j : ℕ) (t : ℝ) : regular j (P.read t) :=
  summable_of_ne_finset_zero (s := P.keys) (fun k hk => by simp [profile,P.zero_off hk t])

def Table.state (P : Table) (t : ℝ) : State := ⟨P.read t,P.legal t,P.regular 5 t⟩

theorem Table.hilbert_continuous (P : Table) : Continuous (fun t => hilbert3 (P.state t)) := by
  let single (k : Lattice) := lp.singleContinuousLinearMap ℝ (fun _ : Lattice => CVec) 2 k
  let terms (k : Lattice) (t : ℝ) := single k (length k ^ 3 • P.read t k)
  have eq : (fun t => hilbert3 (P.state t)) = fun t => ∑ k ∈ P.keys, terms k t := by
    funext t
    apply lp.ext
    funext k
    change length k ^ 3 • P.read t k = _
    simp only [terms,single,lp.singleContinuousLinearMap_apply,lp.coeFn_sum,Finset.sum_apply,
      lp.single_apply,Pi.single_apply]
    by_cases h : k ∈ P.keys
    · simp [h]
    · simp [h,P.zero_off h]
  rw [eq]
  apply continuous_finsetSum
  intro k _
  have c := (continuous_iff_continuousAt.mpr (fun t => (P.read_diff t k).continuousAt)).const_smul (length k ^ 3)
  exact (single k).continuous.comp c

end
end Toromi.Lifetime.Approximation
