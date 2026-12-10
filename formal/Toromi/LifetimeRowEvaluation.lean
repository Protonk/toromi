import Toromi.LifetimeRational
import Toromi.LifetimeTableSnapshot
import Toromi.LifetimeTableDerivative
import Toromi.GlobalControlWindow

namespace Toromi.Lifetime.Arithmetic
open Sobolev PeriodicStability EndpointConversion GlobalControl Approximation Finset
section

def seats (U : Poly) := (U.map (fun m => seat m.k)).toFinset

def rowSquare (inverse : Bool) (U : Poly) (k : Lattice) : ℚ :=
  let n := (coeff U (wave k)).absSq
  if inverse then n / (wave k).sq else n

private theorem rowSquare_pos (b : Bool) (U : Poly) (k : Lattice) : 0 ≤ rowSquare b U k := by
  have pos : 0 ≤ (coeff U (wave k)).absSq := by
    exact_mod_cast (sq_nonneg ‖coefficients U k‖).trans_eq (coefficient_norm_sq _ _)
  have freqPos : 0 ≤ (wave k).sq := by
    exact_mod_cast (sq_nonneg (length k)).trans_eq (frequency_sq _)
  cases b
  · exact pos
  · exact div_nonneg pos freqPos

noncomputable def rowMass (inverse : Bool) (u : Coeffs) (k : Lattice) : ℝ :=
  if inverse then negativeRow u k else ‖u k‖

private theorem rowSquare_sqrt (b : Bool) (U : Poly) (k : Lattice) :
    Real.sqrt (rowSquare b U k) = rowMass b (coefficients U) k := by
  cases b
  · change Real.sqrt ((coeff U (wave k)).absSq:ℝ) = _
    rw [←coefficient_norm_sq,Real.sqrt_sq (norm_nonneg _)]
    rfl
  · simp only [rowSquare,if_true,Rat.cast_div,←frequency_sq,←coefficient_norm_sq,rowMass,negativeRow]
    rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (show 0 ≤ length k from norm_nonneg _)]
    ring

def massBox (inverse : Bool) (U : Poly) (n : ℕ) : Box :=
  ⟨∑ k ∈ seats U, (sqrtBox (rowSquare inverse U k) n).lo,
   ∑ k ∈ seats U, (sqrtBox (rowSquare inverse U k) n).hi⟩

theorem massBox_spec (b : Bool) (U : Poly) (n : ℕ) :
    (massBox b U n).Holds (∑' k, rowMass b (coefficients U) k) ∧
    (massBox b U n).width = (∑ k ∈ seats U, max 1 (rowSquare b U k)) / 2^n := by
  have off (k : Lattice) (hk : k ∉ seats U) : coefficients U k = 0 := by
    apply coefficients_zero _ _ (coeff_outside _ _ ?_)
    intro h
    obtain ⟨m,hm,e⟩ := List.mem_map.mp h
    apply hk
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨m,hm,congrArg seat e⟩)
  rw [tsum_eq_sum (s := seats U) (fun k hk => by simp [rowMass,negativeRow,off k hk])]
  have each (k : Lattice) := sqrtBox_spec _ (rowSquare_pos b U k) n
  simp only [rowSquare_sqrt] at each
  constructor
  · unfold massBox Box.Holds
    push_cast
    exact ⟨sum_le_sum (fun k _ => (each k).1.1),sum_le_sum (fun k _ => (each k).1.2)⟩
  · unfold massBox Box.width
    rw [←sum_sub_distrib,Finset.sum_div]
    exact sum_congr rfl (fun k _ => (each k).2)

def residualSnapshot (P : Table) (r : ℚ) :=
  Sparse.merge (P.derivative.snapshot r) (ProducedMode.constantResidual (P.snapshot r))

theorem residualSnapshot_spec (P : Table) (r : ℚ) :
    coefficients (residualSnapshot P r) =
      P.derivative.read (r:ℝ) - vectorField 1 (P.read (r:ℝ)) := by
  rw [residualSnapshot,OpeningPolynomial.coeff_merge,P.derivative.snapshot_coefficients]
  funext k
  simp only [Pi.add_apply,Pi.sub_apply,FiniteEvolution.residual,P.snapshot_coefficients,sub_eq_add_neg]

theorem sample_wiener (P : Table) (r : ℚ) (n : ℕ) :
    (massBox false (P.snapshot r) n).Holds (wiener (P.read (r:ℝ))) := by
  rw [←P.snapshot_coefficients r]
  exact (massBox_spec false _ _).1

theorem sample_defect (P : Table) (r : ℚ) (n : ℕ) :
    (massBox true (residualSnapshot P r) n).Holds
      (minusOne (P.derivative.read (r:ℝ) - vectorField 1 (P.read (r:ℝ)))) := by
  rw [←residualSnapshot_spec]
  exact (massBox_spec true _ _).1

end
end Toromi.Lifetime.Arithmetic
