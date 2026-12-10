import Toromi.LifetimeTableState
import Toromi.LifetimeComparisonEnclosure

namespace Toromi.Lifetime.Approximation
open Set Sobolev PeriodicStability SuccessorProcedure GlobalControl MeasureTheory
open scoped InnerProductSpace
noncomputable section

def Table.defect (P : Table) (t : ℝ) : Coeffs := P.derivative.read t-vectorField 1 (P.read t)

def Table.rate (P : Table) (t : ℝ) : ℝ := minusOne (P.defect t)

def Table.multiplier (P : Table) := pathWeight (fun t => wiener (P.read t))

def Table.price (P : Table) (a : State) (H : ℝ) :=
  3*minusOne (a.val-P.read 0)+3*∫ t in 0..H, P.multiplier t*P.rate t

def Table.upper (P : Table) (H : ℝ) :=
  P.multiplier H + 3*∫ t in 0..H, P.multiplier t*P.rate t

def Table.outputs (P : Table) := P.keys ∪ (P.keys ×ˢ P.keys).image (fun x => x.1+x.2)

theorem Table.defect_off (P : Table) {k : Lattice} (h : k ∉ P.outputs) (t : ℝ) : P.defect t k = 0 := by
  have hk : k ∉ P.keys := fun hs => h (Finset.mem_union_left _ hs)
  have zero (j : Lattice) : advectTerm (P.read t) (P.read t) k j = 0 := by
    by_cases hj : j ∈ P.keys
    · have hm : k-j ∉ P.keys := fun m => h (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(j,k-j),Finset.mem_product.mpr ⟨hj,m⟩,by dsimp; abel⟩))
      simp [advectTerm,P.zero_off hm]
    · simp [advectTerm,P.zero_off hj]
  simp [Table.defect,vectorField,PeriodicStability.laplacian,bilinear,zero,projection,
    P.zero_off hk,P.derivative.zero_off (show k ∉ P.derivative.keys from hk)]

theorem Table.defect_row_cont (P : Table) (k : Lattice) : Continuous (fun t => P.defect t k) := by
  have c (Q : Table) (j : Lattice) : Continuous (fun t => Q.read t j) :=
    continuous_iff_continuousAt.mpr (fun t => (Q.read_diff t j).continuousAt)
  have raw (t : ℝ) : (∑' j, advectTerm (P.read t) (P.read t) k j) =
      ∑ j ∈ P.keys, advectTerm (P.read t) (P.read t) k j :=
    tsum_eq_sum (fun j hj => by simp [advectTerm,P.zero_off hj])
  have cf : Continuous (fun t => ∑ j ∈ P.keys, advectTerm (P.read t) (P.read t) k j) := by
    apply continuous_finsetSum
    intro j _
    have cj := c P j
    have ck := c P (k-j)
    unfold advectTerm
    fun_prop
  have cb := (projector k).continuous.comp cf
  change Continuous (fun t => P.derivative.read t k -
    ((1:ℝ) • (-(length k)^2 • P.read t k) + projection k (∑' j, advectTerm (P.read t) (P.read t) k j)))
  simp only [one_smul,raw]
  have ck := c P k
  have cd := c P.derivative k
  change Continuous (fun t => P.derivative.read t k -
    (-(length k)^2 • P.read t k + projector k (∑ j ∈ P.keys, advectTerm (P.read t) (P.read t) k j)))
  fun_prop

theorem Table.rate_finite (P : Table) (t : ℝ) :
    P.rate t = ∑ k ∈ P.outputs, negativeRow (P.defect t) k :=
  tsum_eq_sum (fun k hk => by simp [negativeRow,P.defect_off hk])

theorem Table.rate_continuous (P : Table) : Continuous P.rate := by
  have eq : P.rate = fun t => ∑ k ∈ P.outputs, negativeRow (P.defect t) k := funext P.rate_finite
  rw [eq]
  exact continuous_finsetSum _ (fun k _ => continuous_const.mul (P.defect_row_cont k).norm)

theorem Table.receipt (P : Table) (a : State) {H : ℝ} (hH : 0 ≤ H) :
    |observable a - P.multiplier H * observable (P.state H)| ≤ P.price a H := by
  apply observable_residual a P.state P.defect P.rate hH P.hilbert_continuous.continuousOn P.rate_continuous.continuousOn
    (fun t _ => minusOne_nonneg _)
  · intro t _ k
    simpa only [Table.defect,Table.state,Pi.sub_apply,add_sub_cancel] using (P.read_diff t k).hasDerivWithinAt (s := Ici t)
  · intro t _ S
    have s : Summable (negativeRow (P.defect t)) := summable_of_ne_finset_zero (s := P.outputs) (f := negativeRow (P.defect t))
      (fun k hk => by simp [negativeRow,P.defect_off hk])
    exact s.sum_le_tsum S (fun k _ => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))

theorem Table.observable_le_upper (P : Table) {H : ℝ} (hH : 0 ≤ H) :
    observable (P.state 0) ≤ P.upper H := by
  have b := (abs_le.mp (P.receipt (P.state 0) hH)).2
  have hi := mul_le_of_le_one_right (pathWeight_pos (fun t => wiener (P.read t)) H).le
    (G_le_one (flowPrefix (P.state H)))
  change P.multiplier H*observable (P.state H) ≤ P.multiplier H at hi
  have eq : P.price (P.state 0) H = 3*∫ t in 0..H, P.multiplier t*P.rate t := by
    simp [Table.price,Table.state,minusOne,negativeRow]
  rw [eq] at b
  unfold Table.upper
  linarith

end
end Toromi.Lifetime.Approximation
