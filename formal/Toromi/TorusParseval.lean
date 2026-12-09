import Toromi.TorusExtraction
import Toromi.TorusCalculus
import Toromi.FixedReceiver

namespace Toromi.TorusParseval
open Sobolev PeriodicStability TorusSeries TorusExtraction
noncomputable section

/-- The normalized integral of the sum of the squared component magnitudes. -/
def spatialSquare (v : Fin 3 → Point → ℂ) : ℝ :=
  (Interpretation.fourierCoeff (fun x y z =>
    ((∑ j, ‖v j (point x y z)‖ ^ 2 : ℝ) : ℂ)) (EndpointConversion.wave 0)).re

/-- A real, absolutely summable vector Fourier series has the same squared
energy norm in the normalized cube integral and on the full signed lattice. -/
theorem parseval (a : Coeffs) (realPair : ∀ k, a (-k) = conjVec (a k))
    (ha : Summable (profile 0 a)) : spatialSquare (velocity a) = FixedReceiver.l2 a ^ 2 := by
  let product (i : Fin 3) (k p : Lattice) := a p i * a (k-p) i
  let density (i : Fin 3) (k : Lattice) := ∑' p, product i k p
  have rowNorm (i) : Summable (fun z : Lattice × Lattice => ‖product i z.1 z.2‖) :=
    routes.summable_iff.mpr (Summable.mul_norm (f := fun p => a p i) (g := fun q => a q i)
      (component a i ha) (component a i ha))
  have densityNorm (i) : Summable (fun k => ‖density i k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => norm_tsum_le_tsum_norm ((rowNorm i).prod_factor k)) (rowNorm i).prod
  have allNorm : Summable (fun k => ‖∑ i, density i k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun _ => norm_sum_le _ _) (summable_sum (fun i _ => densityNorm i))
  have componentPair (i : Fin 3) (k : Lattice) : a (-k) i = star (a k i) := by
    rw [realPair]; rfl
  have square (i : Fin 3) (x : Point) :
      ((‖velocity a i x‖^2 : ℝ) : ℂ) = series (density i) x := by
    have conj := TorusCalculus.conjugate_series (fun k => a k i) (componentPair i) x
    change star (velocity a i x) = velocity a i x at conj
    rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
    change velocity a i x * star (velocity a i x) = _
    rw [conj]
    exact multiply _ _ (component a i ha) (component a i ha) x
  have synth (x : Point) : ((∑ i, ‖velocity a i x‖^2 : ℝ) : ℂ) =
      series (fun k => ∑ i, density i k) x := by
    rw [Complex.ofReal_sum,TorusCalculus.series_sum density densityNorm]
    exact Finset.sum_congr rfl (fun i _ => square i x)
  have diagonal (p : Lattice) : (∑ i, product i 0 p) = ((‖a p‖^2 : ℝ) : ℂ) := by
    simp only [product,zero_sub,componentPair,EuclideanSpace.norm_sq_eq,Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => (Complex.mul_conj _).trans
      (congrArg Complex.ofReal (Complex.normSq_eq_norm_sq _))
  unfold spatialSquare
  simp_rw [synth]
  rw [extract _ allNorm]
  change (∑ i, ∑' p, product i 0 p).re = _
  rw [←Summable.tsum_finsetSum (fun i _ => ((rowNorm i).prod_factor 0).of_norm)]
  simp_rw [diagonal]
  rw [←Complex.ofReal_tsum, Complex.ofReal_re, FixedReceiver.l2, totalSize,
    Real.sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _))]

/-- Retaining the reference makes the same identity apply to the spatial
difference, with all cross terms and signed frequencies present. -/
theorem difference (a b : Coeffs) (realPair : ∀ k, (a-b) (-k) = conjVec ((a-b) k))
    (ha : Summable (profile 0 a)) (hb : Summable (profile 0 b)) :
    spatialSquare (fun j x => velocity a j x - velocity b j x) = FixedReceiver.l2 (a-b)^2 := by
  have ab : Summable (profile 0 (a-b)) := by
    apply Summable.of_nonneg_of_le (fun k => by simp [profile]) _ (ha.add hb)
    intro k
    simpa only [profile,pow_zero,one_mul,Pi.sub_apply] using norm_sub_le (a k) (b k)
  have sub : velocity (a-b) = fun j x => velocity a j x - velocity b j x := by
    funext j x
    exact TorusCalculus.series_sub (component a j ha) (component b j hb) x
  rw [←sub]
  exact parseval (a-b) realPair ab

end
end Toromi.TorusParseval
