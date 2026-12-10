import Toromi.CollectiveData

namespace Toromi.CollectiveTrial
open Sobolev PeriodicStability EndpointConversion OpeningPolynomial PeriodicL2 FixedReceiver SuccessorBudget
open Set
noncomputable section

def step : ℝ := 1/262144
def eta : ℝ := 1/64

def state (b : Bool) : SuccessorProcedure.State :=
  ⟨coefficients (seed b), FiniteEvolution.admissible _ (geometry b).1 (geometry b).2.1
    (geometry b).2.2.1, finite_square_summable 5 _⟩

theorem life_mass (b : Bool) : SuccessorProcedure.before (PeriodicIVP.flow.limit (state b)) step ∧
    ∀ s ∈ Icc 0 step, Summable (EndpointConversion.weighted (PeriodicIVP.flow.value (state b) s).val) ∧
      (∑' k, EndpointConversion.weighted (PeriodicIVP.flow.value (state b) s).val k) ≤ 68 := by
  have ha := NextWitness.weighted_table (seed b)
  have st : (∑' k, EndpointConversion.weighted (state b).val k) ≤ 34 :=
    ha.2.trans (by rw [(initial_rows b).1]; norm_num)
  have root : Real.sqrt step = 1/512 := Real.sqrt_eq_iff_eq_sq (by norm_num [step]) (by norm_num) |>.mpr (by norm_num [step])
  simpa only [zero_add] using OpeningWeight.restart_budget PeriodicIVP.flow (state b)
    (a := 0) (H := step) (A := 34) (B := 68) le_rfl (PeriodicIVP.flow.positive _)
    (by rw [PeriodicIVP.flow.initial]; exact ha.1)
    (by simpa only [PeriodicIVP.flow.initial] using st) (by norm_num) (by rw [root]; norm_num)

def field (b : Bool) (s : ℝ) : Coeffs := coefficients (seed b) + s • coefficients (jet b)
def curve (b : Bool) (q : ℕ) (s : ℝ) : Hilbert := row q (seed b) + s • row q (jet b)

theorem modes (b : Bool) (q : ℕ) (s : ℝ) (k : Lattice) :
    curve b q s k = PeriodicStability.weighted q (field b s) k := by
  change length k^q • coefficients (seed b) k + s • (length k^q • coefficients (jet b) k) = _
  simp only [field,PeriodicStability.weighted,Pi.add_apply,Pi.smul_apply,smul_add]
  module

theorem reg (b : Bool) (q : ℕ) (s : ℝ) : regular q (field b s) := by
  have h := (lp.memℓp (curve b q s)).summable (by norm_num : 0 < (2:ENNReal).toReal)
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,modes,norm_weighted,regular] using h

private theorem jlegal (b : Bool) : admissible (coefficients (jet b)) :=
  FiniteEvolution.admissible _ (geometry b).2.2.2.1 (geometry b).2.2.2.2.1 (geometry b).2.2.2.2.2
private def vs (b : Bool) := MildState.packed _ (finite_square_summable 3 (seed b)) (state b).property.1
private def js (b : Bool) := MildState.packed _ (finite_square_summable 3 (jet b)) (jlegal b)
private theorem raw_vs (b : Bool) : MildState.raw (vs b) = coefficients (seed b) :=
  raw_table (seed b) (state b).property.1
private theorem raw_js (b : Bool) : MildState.raw (js b) = coefficients (jet b) := raw_table _ (jlegal b)
private theorem as_raw (b : Bool) (s : ℝ) : MildState.raw (vs b + s • js b) = field b s := by
  rw [raw_sum,raw_scale,raw_vs,raw_js]; rfl

theorem legal (b : Bool) (s : ℝ) : admissible (field b s) := as_raw b s ▸ MildState.raw_admissible _

theorem product (b : Bool) (s : ℝ) (k : Lattice) :
    bilinear (field b s) (field b s) k = coefficients (Sparse.B (seed b) (seed b)) k +
      s • (coefficients (Sparse.B (seed b) (jet b)) k + coefficients (Sparse.B (jet b) (seed b)) k) +
      s^2 • coefficients (Sparse.B (jet b) (jet b)) k := by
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

def residue (b : Bool) (s : ℝ) := s • row 3 (R1 b) + s^2 • row 3 (R2 b)

theorem equation (b : Bool) (s : ℝ) (i : Lattice) :
    row 3 (jet b) i = PeriodicStability.weighted 3 (vectorField 1 (field b s)) i + residue b s i := by
  let w := length i^3
  change w • coefficients (jet b) i = w • vectorField 1 (field b s) i +
    (s • (w • coefficients (R1 b) i) + s^2 • (w • coefficients (R2 b) i))
  rw [vectorField,one_smul,product]
  simp only [R1,R2,coeff_merge,coeff_scale,coeff_lap,Pi.add_apply,Pi.smul_apply,
    Rat.cast_neg,Rat.cast_one,field,PeriodicStability.laplacian]
  conv_lhs => rw [jet,ThreeShear.first,coeff_merge,coeff_lap]
  simp only [Pi.add_apply,PeriodicStability.laplacian]
  module

theorem gradient (b : Bool) {s : ℝ} (hs : s ∈ Icc 0 step) :
    Summable (profile 1 (field b s)) ∧ (∑' k,profile 1 (field b s) k) ≤ 10 := by
  have A := fourier_majorant 1 (seed b)
  have D := fourier_majorant 1 (jet b)
  let g k := profile 1 (coefficients (seed b)) k + s*profile 1 (coefficients (jet b)) k
  have sg : Summable g := A.1.add (D.1.mul_left s)
  have pt (k : Lattice) : profile 1 (field b s) k ≤ g k := by
    have h := norm_add_le (coefficients (seed b) k) (s • coefficients (jet b) k)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1] at h
    apply (mul_le_mul_of_nonneg_left h (pow_nonneg (norm_nonneg _) 1)).trans_eq
    dsimp only [g,profile,length]
    ring
  have su := Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)) pt sg
  refine ⟨su,(su.tsum_le_tsum pt sg).trans ?_⟩
  rw [show (∑' k,g k) = (∑' k,profile 1 (coefficients (seed b)) k)+s*(∑' k,profile 1 (coefficients (jet b)) k) by
    simp only [g,A.1.tsum_add (D.1.mul_left s),tsum_mul_left]]
  have x := A.2.trans (by rw [(initial_rows b).2.2.2.1]; norm_num : _ ≤ (9:ℝ))
  have y := D.2.trans (by rw [(initial_rows b).2.2.2.2.1]; norm_num : _ ≤ (89:ℝ))
  have tiny : s ≤ 1/262144 := hs.2
  linarith only [x,mul_le_mul_of_nonneg_left y hs.1,tiny]

theorem norm_table (p : Poly) : l2 (coefficients p)^2 = (Collision.hsq 0 p : ℝ) := by
  have e : profile 0 (coefficients p) = fun i => ‖coefficients p i‖ := by funext i; simp [profile]
  simpa only [e,l2] using finite_norm_sq 0 p

private theorem row_cost {p : Poly} (z : meanZero p = true) {a : ℚ}
    (ha : 0 ≤ a) (price : Collision.hsq 0 p ≤ a^2) : ‖unweight (row 3 p)‖ ≤ (a:ℝ) := by
  have zero : coefficients p 0 = 0 := coefficients_zero _ _ (of_decide_eq_true z)
  rw [unweight_norm zero (fun _ => rfl)]
  apply le_of_sq_le_sq _ (by exact_mod_cast ha)
  change l2 (coefficients p)^2 ≤ (a:ℝ)^2
  rw [norm_table]
  exact_mod_cast price

theorem residual_bound (b : Bool) {s : ℝ} (hs : s ∈ Icc 0 step) :
    ‖unweight (residue b s)‖ ≤ 74*s := by
  obtain ⟨_,_,_,z1,z2,c1,c2⟩ := defect_rows b
  have h1 := row_cost z1 (a := 73) (by norm_num) (by rw [c1]; norm_num)
  have h2 := row_cost z2 (a := 56) (by norm_num) (by rw [c2]; norm_num)
  push_cast at h1 h2
  simp only [residue,map_add,map_smul]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hs.1,abs_of_nonneg (sq_nonneg s)]
  have h := add_le_add (mul_le_mul_of_nonneg_left h1 hs.1) (mul_le_mul_of_nonneg_left h2 (sq_nonneg s))
  exact h.trans (by have t : s ≤ 1/262144 := hs.2; nlinarith only [mul_nonneg hs.1 (sub_nonneg.mpr t)])

end
end Toromi.CollectiveTrial
