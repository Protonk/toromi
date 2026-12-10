import Toromi.NextWitnessAffineCosts
import Toromi.NextWitness

namespace Toromi.NextWitness.Affine
open Sobolev PeriodicStability EndpointConversion OpeningPolynomial PeriodicL2 FixedReceiver SuccessorBudget
open Set
noncomputable section

def field (b : Bool) (s : ℝ) : Coeffs := coefficients (snapshot b) + s • coefficients J
def curve (b : Bool) (q : ℕ) (s : ℝ) : Hilbert := row q (snapshot b) + s • row q J

theorem modes (b : Bool) (q : ℕ) (s : ℝ) (k : Lattice) :
    curve b q s k = PeriodicStability.weighted q (field b s) k := by
  change length k^q • coefficients (snapshot b) k + s • (length k^q • coefficients J k) = _
  simp only [field,PeriodicStability.weighted,Pi.add_apply,Pi.smul_apply,smul_add]
  module

theorem reg (b : Bool) (q : ℕ) (s : ℝ) : regular q (field b s) := by
  have h := (lp.memℓp (curve b q s)).summable (by norm_num : 0 < (2:ENNReal).toReal)
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,modes,norm_weighted,regular] using h

private theorem jlegal : admissible (coefficients J) := FiniteEvolution.admissible _ legalJ.1 legalJ.2.1 legalJ.2.2
private def vs (b : Bool) := MildState.packed _ (finite_square_summable 3 (snapshot b)) (state b).property.1
private def js := MildState.packed _ (finite_square_summable 3 J) jlegal
private theorem raw_vs (b : Bool) : MildState.raw (vs b) = coefficients (snapshot b) :=
  raw_table (snapshot b) (state b).property.1
private theorem raw_js : MildState.raw js = coefficients J := raw_table J jlegal
private theorem as_raw (b : Bool) (s : ℝ) : MildState.raw (vs b + s • js) = field b s := by
  rw [raw_sum,raw_scale,raw_vs,raw_js]; rfl

theorem legal (b : Bool) (s : ℝ) : admissible (field b s) := as_raw b s ▸ MildState.raw_admissible _

theorem product (b : Bool) (s : ℝ) (k : Lattice) :
    bilinear (field b s) (field b s) k = coefficients (Sparse.B (snapshot b) (snapshot b)) k +
      s • (coefficients (Sparse.B (snapshot b) J) k + coefficients (Sparse.B J (snapshot b)) k) +
      s^2 • coefficients (Sparse.B J J) k := by
  rw [←as_raw,←decode_product]
  have addL (x y z : MildState.State) : MildState.product (x+y) z = MildState.product x z + MildState.product y z :=
    MildState.bounded_product.add_left x y z
  have addR (x y z : MildState.State) : MildState.product x (y+z) = MildState.product x y + MildState.product x z :=
    MildState.bounded_product.add_right x y z
  have scaleL (r : ℝ) (x y : MildState.State) : MildState.product (r • x) y = r • MildState.product x y :=
    MildState.bounded_product.smul_left r x y
  have scaleR (r : ℝ) (x y : MildState.State) : MildState.product x (r • y) = r • MildState.product x y :=
    MildState.bounded_product.smul_right r x y
  simp only [addL,addR,scaleL,scaleR,map_add,map_smul,decode_product,raw_vs,raw_js,FiniteEvolution.bilinear]
  module

def residue (b : Bool) (s : ℝ) := row 3 (R0 (snapshot b)) + s • row 3 (R1 (snapshot b)) + s^2 • row 3 R2

theorem equation (b : Bool) (s : ℝ) (k : Lattice) :
    row 3 J k = PeriodicStability.weighted 3 (vectorField 1 (field b s)) k + residue b s k := by
  let w := length k^3
  change w • coefficients J k = w • vectorField 1 (field b s) k +
    (w • coefficients (R0 (snapshot b)) k + s • (w • coefficients (R1 (snapshot b)) k) +
      s^2 • (w • coefficients R2 k))
  rw [vectorField,one_smul,product]
  simp only [R0,R1,R2,coeff_merge,coeff_scale,ThreeShear.first,coeff_lap,
    Pi.add_apply,Pi.smul_apply,Rat.cast_neg,Rat.cast_one,field,PeriodicStability.laplacian]
  module

theorem gradient (b : Bool) {s : ℝ} (hs : s ∈ Icc 0 duration) :
    Summable (profile 1 (field b s)) ∧ (∑' k,profile 1 (field b s) k) ≤ 6 := by
  have A := fourier_majorant 1 (snapshot b)
  have D := fourier_majorant 1 J
  let g k := profile 1 (coefficients (snapshot b)) k + s*profile 1 (coefficients J) k
  have sg : Summable g := A.1.add (D.1.mul_left s)
  have pt (k : Lattice) : profile 1 (field b s) k ≤ g k := by
    have h := norm_add_le (coefficients (snapshot b) k) (s • coefficients J k)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1] at h
    apply (mul_le_mul_of_nonneg_left h (pow_nonneg (norm_nonneg _) 1)).trans_eq
    dsimp only [g,profile,length]
    ring
  have su := Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)) pt sg
  refine ⟨su,(su.tsum_le_tsum pt sg).trans ?_⟩
  rw [show (∑' k,g k) = (∑' k,profile 1 (coefficients (snapshot b)) k)+s*(∑' k,profile 1 (coefficients J) k) by
    simp only [g,A.1.tsum_add (D.1.mul_left s),tsum_mul_left]]
  have x := A.2.trans (by exact_mod_cast (bounds b).2.1 : _ ≤ (5:ℝ))
  have y := D.2.trans (by exact_mod_cast (bounds b).2.2.2 : _ ≤ (22:ℝ))
  have tiny : s ≤ 1/22 := hs.2.trans (by norm_num [duration,tau])
  linarith only [x,mul_le_mul_of_nonneg_left y hs.1,tiny]

theorem residual_bound (b : Bool) {s : ℝ} (hs : s ∈ Icc 0 duration) :
    ‖unweight (residue b s)‖ ≤ 2/10^9 := by
  obtain ⟨a,j,h⟩ := residual_costs b
  simp only [residue,map_add,map_smul]
  apply (norm_add_le ..).trans
  apply (add_le_add (norm_add_le ..) le_rfl).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hs.1,abs_of_nonneg (sq_nonneg s)]
  calc _ ≤ 1/10^9 + duration*20000 + duration^2*44000 := by
          exact add_le_add (add_le_add a (mul_le_mul hs.2 j (norm_nonneg _) (hs.1.trans hs.2)))
            (mul_le_mul (pow_le_pow_left₀ hs.1 hs.2 2) h (norm_nonneg _) (sq_nonneg _))
       _ ≤ _ := by norm_num [duration,tau]

end
end Toromi.NextWitness.Affine
