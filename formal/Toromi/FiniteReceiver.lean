import Toromi.FixedReceiver
import Toromi.ProducedMode
import Toromi.Orthogonality

namespace Toromi.FiniteReceiver
open Sobolev FixedReceiver Finset
open scoped InnerProductSpace
noncomputable section

private def lattice : Wave ≃ Lattice where
  toFun k := (k.x,k.y,k.z)
  invFun k := ⟨k.1,k.2.1,k.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def liftVec (v : Vec) : CVec :=
  WithLp.toLp 2 (fun j => Interpretation.embed (Interpretation.component j v))

def liftField (U : Poly) (p : Lattice) := liftVec (coeff U (lattice.symm p))

private def rationalTerm (a b : Vec) : ℚ :=
  ProducedMode.read (b.mul ((⟨0,-1⟩ : Gaussian).times (dotK ProducedMode.outputKey a)))

private theorem embed_term (a b : Vec) :
    term (liftVec a) (liftVec b) = (rationalTerm a b : ℝ) := by
  simp [term,work,key,freq,test,liftVec,Interpretation.component,Interpretation.embed,
    PiLp.inner_apply,Fin.sum_univ_three,RCLike.inner_apply,Matrix.cons_val_two,
    rationalTerm,ProducedMode.read,Vec.mul,Gaussian.times,dotK,ProducedMode.outputKey,
    Gaussian.scale,Gaussian.plus,Complex.mul_re,Complex.mul_im]
  ring

private def row (U : Poly) (p : Wave) : ℚ :=
  rationalTerm (coeff U p) (coeff U (lattice.symm (key-lattice p)))

private def total (U : Poly) := ((keys U).map (row U)).sum

private theorem sum_cast (ks : List Wave) (h : ks.Nodup) (f : Wave → ℚ) :
    (∑ k ∈ ks.toFinset, (f k : ℝ)) = ((ks.map f).sum : ℚ) := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨hk, ht⟩ := List.nodup_cons.mp h
    simp [hk,ih ht]

theorem full_reading (U : Poly) : reading (liftField U) (liftField U) = (total U : ℝ) := by
  have point (p : Lattice) : term (liftField U p) (liftField U (key-p)) =
      (row U (lattice.symm p) : ℝ) := by
    simpa only [liftField,row,Equiv.apply_symm_apply] using
      embed_term (coeff U (lattice.symm p)) (coeff U (lattice.symm (key-p)))
  have off (p : Wave) (hp : p ∉ (keys U).toFinset) : (row U p : ℝ) = 0 := by
    have hc : coeff U p = Vec.zero := by
      apply coeff_outside
      rintro hm
      obtain ⟨m,inside,rfl⟩ := List.mem_map.mp hm
      apply hp
      simp only [List.mem_toFinset,keys,List.mem_reverse,List.mem_dedup,List.mem_flatMap]
      exact ⟨m,inside,.head _⟩
    simp [row,hc,rationalTerm,ProducedMode.read,Vec.zero,Vec.mul,Gaussian.zero,
      Gaussian.times,dotK,Gaussian.scale,Gaussian.plus]
  calc _ = ∑' p : Lattice, (row U (lattice.symm p) : ℝ) := tsum_congr point
       _ = ∑' p : Wave, (row U p : ℝ) := lattice.symm.tsum_eq (fun k => (row U k : ℝ))
       _ = ∑ p ∈ (keys U).toFinset, (row U p : ℝ) := (hasSum_sum_of_ne_finset_zero off).tsum_eq
       _ = _ := sum_cast _ (List.nodup_reverse.mpr (List.nodup_dedup _)) _

private def selected (U : Poly) :=
  row U (lattice.symm produced) + row U (lattice.symm (key-produced)) +
  (row U (lattice.symm (-produced)) + row U (lattice.symm (key+produced)))

theorem selected_reading (U : Poly) : pairReading (liftField U) = (selected U : ℝ) := by
  unfold pairReading selected row liftField
  simp only [embed_term,Equiv.apply_symm_apply, sub_sub_cancel,sub_neg_eq_add,
    sub_add_eq_sub_sub,sub_self,zero_sub,Rat.cast_add]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem reference_fiber :
    total ProducedMode.reference = ProducedMode.readB ProducedMode.reference ProducedMode.reference ∧
    selected ProducedMode.reference =
      ProducedMode.readB (ProducedMode.pairPart ProducedMode.reference) (ProducedMode.remainder ProducedMode.reference) +
      ProducedMode.readB (ProducedMode.remainder ProducedMode.reference) (ProducedMode.pairPart ProducedMode.reference) +
      ProducedMode.readB (ProducedMode.pairPart ProducedMode.reference) (ProducedMode.pairPart ProducedMode.reference) := by
  decide +kernel

/-- This comparison starts with the real full-lattice work and matches its
positive margin to the two independent rational calculations. -/
theorem center_margins :
    (3/16-1/1000)*(ProducedMode.tau : ℝ)^2 ≤ reading (liftField ProducedMode.reference)
      (liftField ProducedMode.reference) ∧
    (3/16-1/1000)*(ProducedMode.tau : ℝ)^2 ≤ pairReading (liftField ProducedMode.reference) := by
  rw [full_reading,selected_reading,reference_fiber.1,reference_fiber.2]
  have castBound (x : ℚ) (h : (3/16-1/1000)*ProducedMode.tau^2 ≤ x) :
      (3/16-1/1000)*(ProducedMode.tau:ℝ)^2 ≤ (x:ℝ) := by
    have ch := (Rat.cast_le (K := ℝ)).2 h
    push_cast at ch
    exact ch
  exact ⟨castBound _ ProducedMode.successor_readings.2.1,castBound _ ProducedMode.successor_readings.2.2.1⟩

end
end Toromi.FiniteReceiver
